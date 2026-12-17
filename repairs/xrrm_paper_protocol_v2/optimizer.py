"""Upstream-matched update kernel for prospective xRRM training.

No production trainer/sampler/checkpoint is provided here. The caller supplies
one completed Algorithm-2 TrainingStep at a time and owns the data cursor.
"""
from __future__ import annotations
from dataclasses import dataclass
from typing import Any
import importlib
import math
import torch
from repairs.xrrm_paper_protocol_v1.protocol import Config, ProtocolError


def warmup_lr(base_lr: float, update: int, warmup: int) -> float:
    if type(update) is not int or update < 1:
        raise ProtocolError("optimizer update number must be positive")
    return base_lr * min(update / max(1, warmup), 1.0)


def scheduled_lr(base_lr: float, update: int, config: Config) -> float:
    """Upstream warmup/cosine schedule indexed by committed optimizer updates."""
    if update < config.warmup_updates:
        return warmup_lr(base_lr, update, config.warmup_updates)
    progress = (update - config.warmup_updates) / max(1, config.total_updates - config.warmup_updates)
    return base_lr * (config.lr_min_ratio + max(0., (1-config.lr_min_ratio) * .5 * (1+math.cos(math.pi*progress))))


class DenseEMA:
    """Upstream EMA semantics: every trainable parameter, never buffers."""
    def __init__(self, module: torch.nn.Module, rate: float):
        self.rate = rate
        self.shadow = {name: p.detach().clone() for name,p in self._named(module).items()}

    def _named(self, module):
        return {name: p for name,p in module.named_parameters() if p.requires_grad}

    @torch.no_grad()
    def update(self, module):
        named = self._named(module)
        if set(named) != set(self.shadow):
            raise ProtocolError("EMA parameter set changed")
        for name,p in named.items():
            self.shadow[name].mul_(self.rate).add_(p.detach(),alpha=1-self.rate)

    @torch.no_grad()
    def copy_to(self, module):
        named = self._named(module)
        if set(named) != set(self.shadow):
            raise ProtocolError("EMA parameter identities differ")
        for name, param in named.items():
            param.copy_(self.shadow[name].to(param))

    def state_dict(self):
        return {"rate":self.rate,"shadow":{k:v.detach().clone() for k,v in self.shadow.items()}}

    def load_state_dict(self,state,module):
        if float(state.get("rate",-1)) != self.rate:
            raise ProtocolError("EMA rate changed across resume")
        names=self._named(module)
        shadow=state.get("shadow")
        if not isinstance(shadow,dict) or set(shadow)!=set(names):
            raise ProtocolError("EMA parameter identities differ")
        if any(not isinstance(shadow[name], torch.Tensor) or shadow[name].shape != param.shape
               or not bool(torch.isfinite(shadow[name]).all()) for name,param in names.items()):
            raise ProtocolError("EMA tensor shape mismatch")
        self.shadow={name:shadow[name].detach().to(param).clone() for name,param in names.items()}


@dataclass
class UpdateReceipt:
    update: int
    dense_lr: float
    sparse_lr: float
    sparse_unique_ids: int
    task_loss: float
    q_loss: float
    diagnostic_adamw: bool


class CandidateUpdate:
    """One winner/Q backward, sparse SignSGD, dense AdamATan2, EMA update.

    Sparse local leaves are reset only after their duplicate-ID gradients have
    been aggregated globally. Partial optimizer writes are not resumable: a
    production trainer must checkpoint only after this call has committed.
    """
    def __init__(self, pool: torch.nn.Module, config: Config, *, initial_update: int=0):
        self.pool=pool
        self.config=config.validate()
        if type(initial_update) is not int or initial_update < 0 or initial_update > config.total_updates:
            raise ProtocolError("invalid starting optimizer update")
        self.update=initial_update
        params = [p for p in pool.parameters() if p.requires_grad]
        if not params:
            raise ProtocolError("dense optimizer has no trainable parameters")
        if config.diagnostic_adamw:
            self.dense=torch.optim.AdamW(params,lr=0.0,betas=config.betas,weight_decay=config.weight_decay)
        else:
            try:
                from scripts.optimizer_compat import load_adam_atan2
                AdamATan2=load_adam_atan2()
            except (ImportError,RuntimeError) as exc:
                raise ProtocolError("real AdamATan2 is unavailable; no silent AdamW fallback") from exc
            self.dense=AdamATan2(params,lr=0.0,betas=config.betas,weight_decay=config.weight_decay)
        if torch.distributed.is_initialized() and torch.distributed.get_world_size() != 1:
            raise ProtocolError("dynamic compaction currently supports single-rank training only")
        try:
            native = importlib.import_module("models.sparse_embedding")
            SparseSignSGD = native.CastedSparseEmbeddingSignSGD_Distributed
        except (ImportError, AttributeError) as exc:
            raise ProtocolError("native TRM sparse SignSGD unavailable; load real TRM inner first") from exc
        embedding = self.pool.inner.puzzle_emb
        # The native optimizer identifies [local leaf, IDs, real weights]. Rebind
        # the two ephemeral tensors on each update, never allocate padded rows.
        self._empty_leaf = embedding.weights.new_empty((0, embedding.weights.shape[1]), requires_grad=True)
        self._empty_ids = torch.empty(0, dtype=torch.long, device=embedding.weights.device)
        self.sparse = SparseSignSGD([self._empty_leaf, self._empty_ids, embedding.weights],
            world_size=1, lr=0., weight_decay=config.puzzle_emb_weight_decay)
        self.ema=DenseEMA(pool,config.ema_rate)

    @torch.no_grad()
    def _sparse_sign_step(self,local_grad,ids,rate):
        embedding=self.pool.inner.puzzle_emb
        if (local_grad.ndim!=2 or ids.ndim!=1 or len(ids)!=len(local_grad) or
                len(local_grad)==0 or not torch.isfinite(local_grad).all()):
            raise ProtocolError("invalid local sparse gradient/IDs")
        if torch.any(ids < 0) or torch.any(ids >= len(embedding.weights)):
            raise ProtocolError("sparse puzzle ID out of range")
        unique, inverse = ids.to(torch.long).unique(return_inverse=True)
        aggregate = local_grad.new_zeros((len(unique), local_grad.shape[-1]))
        aggregate.scatter_add_(0, inverse[:, None].expand_as(local_grad), local_grad)
        if not bool(torch.isfinite(aggregate).all()):
            raise FloatingPointError("non-finite aggregated sparse gradient")
        leaf = embedding.local_weights
        if leaf is None or leaf.grad is not local_grad:
            # Also support direct isolated optimizer tests without altering weights
            # by hand: still run the actual upstream optimizer class.
            leaf = local_grad.new_empty(local_grad.shape, requires_grad=True)
            leaf.grad = local_grad
        group = self.sparse.param_groups[0]
        group["params"] = [leaf, ids, embedding.weights]
        group["lr"] = rate
        try:
            self.sparse.step()
        finally:
            group["params"] = [self._empty_leaf, self._empty_ids, embedding.weights]
        return len(unique)

    def state_dict(self):
        if self.pool.inner.puzzle_emb.local_weights is not None:
            raise ProtocolError("serialize optimizer only after completed replay update")
        return {"update": self.update, "dense_optimizer": self.dense.state_dict(),
                "sparse_optimizer": self.sparse.state_dict(),
                "sparse_optimizer_class": type(self.sparse).__module__ + "." + type(self.sparse).__name__,
                "schedule": {name: getattr(self.config, name) for name in
                    ("total_updates", "warmup_updates", "lr", "puzzle_emb_lr", "lr_min_ratio")},
                "ema": self.ema.state_dict(), "optimizer_class": type(self.dense).__module__ + "." + type(self.dense).__name__,
                "embedding_semantics": "current_parameters_per_reasoning_forward",
                "diagnostic_adamw": self.config.diagnostic_adamw}

    def load_state_dict(self, state):
        expected = type(self.dense).__module__ + "." + type(self.dense).__name__
        if (not isinstance(state, dict) or state.get("optimizer_class") != expected
                or state.get("diagnostic_adamw") is not self.config.diagnostic_adamw
                or state.get("embedding_semantics") != "current_parameters_per_reasoning_forward"
                or type(state.get("update")) is not int or not 0 <= state["update"] <= self.config.total_updates):
            raise ProtocolError("optimizer class/config/update mismatch")
        if self.pool.inner.puzzle_emb.local_weights is not None:
            raise ProtocolError("cannot restore optimizer during replay")
        sparse_class = type(self.sparse).__module__ + "." + type(self.sparse).__name__
        schedule = {name: getattr(self.config, name) for name in
                    ("total_updates", "warmup_updates", "lr", "puzzle_emb_lr", "lr_min_ratio")}
        if state.get("sparse_optimizer_class") != sparse_class or state.get("schedule") != schedule:
            raise ProtocolError("sparse optimizer or schedule mismatch")
        self.dense.load_state_dict(state["dense_optimizer"])
        self.sparse.load_state_dict(state["sparse_optimizer"])
        self.ema.load_state_dict(state["ema"], self.pool)
        self.update = state["update"]
        # AdamATan2 fused CUDA kernels require all state tensors on the
        # corresponding parameter device after PyTorch's generic load.
        if not self.config.diagnostic_adamw:
            for param, tensors in self.dense.state.items():
                for key in ("step", "exp_avg", "exp_avg_sq"):
                    if isinstance(tensors.get(key), torch.Tensor):
                        tensors[key] = tensors[key].to(param.device)

    def __call__(self,result)->UpdateReceipt:
        if self.update >= self.config.total_updates:
            raise ProtocolError("optimizer budget exhausted")
        sparse=self.pool.inner.puzzle_emb
        if sparse.local_weights is None or sparse.local_ids is None:
            raise ProtocolError("winner replay did not create sparse local leaf")
        if (result.loss.ndim != 0 or not bool(torch.isfinite(result.loss))
                or not bool(torch.isfinite(result.task_loss)) or not bool(torch.isfinite(result.q_loss))):
            raise FloatingPointError("non-finite training loss")
        self.dense.zero_grad(set_to_none=True)
        result.loss.backward()
        if sparse.local_weights.grad is None:
            raise ProtocolError("winner replay sparse gradient absent")
        for param in self.pool.parameters():
            if param.grad is not None and not torch.isfinite(param.grad).all():
                raise FloatingPointError("non-finite dense gradient")
        next_step=self.update+1
        sparse_lr=scheduled_lr(self.config.puzzle_emb_lr,next_step,self.config)
        dense_lr=scheduled_lr(self.config.lr,next_step,self.config)
        for group in self.dense.param_groups:group["lr"]=dense_lr
        unique=self._sparse_sign_step(sparse.local_weights.grad,sparse.local_ids,sparse_lr)
        self.dense.step()
        self.dense.zero_grad(set_to_none=True)
        self.ema.update(self.pool)
        sparse.clear()
        self.update=next_step
        return UpdateReceipt(update=self.update,dense_lr=dense_lr,sparse_lr=sparse_lr,
                             sparse_unique_ids=unique,task_loss=float(result.task_loss.detach()),
                             q_loss=float(result.q_loss.detach()),diagnostic_adamw=self.config.diagnostic_adamw)
