"""Exercise all three gradient rules on a tiny CPU-only puzzle batch."""
import torch
from crrm_lab.common import TRM_ROOT
from crrm_lab.models import LabPool
from repairs.xrrm_paper_protocol_v1.protocol import Config
from repairs.xrrm_paper_protocol_v2.model import load_trm_inner


def run(rule):
    torch.manual_seed(17)
    cfg = Config(hidden_size=16, num_heads=1, h_cycles=3, l_cycles=2, l_layers=1,
                 puzzle_emb_ndim=16, puzzle_emb_len=1, batch_size=3,
                 train_candidates=3, train_max_steps=3, total_updates=20,
                 warmup_updates=2, forward_dtype="float32", diagnostic_adamw=True).validate()
    meta = {"seq_len": 81, "vocab_size": 11, "num_puzzle_identifiers": 8}
    inner, _ = load_trm_inner(TRM_ROOT, cfg, meta)
    net = LabPool(inner, cfg, winner_rule=rule).train()
    net.bind_update_counter(lambda: 0)
    labels = torch.tensor([2 + (3*r + r//3 + c) % 9 for r in range(9) for c in range(9)]).repeat(3, 1)
    clues = labels.clone()
    for i in range(3):
        clues[i, i::3] = 0
    batch = dict(inputs=clues, labels=labels, puzzle_identifiers=torch.arange(3))
    step = net.training_step(batch, net.initial_carry(9, "cpu"), 3)
    step.loss.backward()
    grads = [p.grad for p in net.parameters() if p.grad is not None]
    if not torch.isfinite(step.loss) or not grads or not all(torch.isfinite(g).all() for g in grads):
        raise RuntimeError("Nonfinite loss or missing/invalid gradients")
    if not any(torch.count_nonzero(g) for g in grads):
        raise RuntimeError("No nonzero gradients")
    print(f"{rule:6s}   loss={step.loss.item():.5f}   gradients={len(grads)}")
    return step.loss.detach(), step.winner


if __name__ == "__main__":
    torch.set_num_threads(1)
    first = run("min")
    run("random")
    run("mean")
    for a, b in zip(first, run("min")):
        torch.testing.assert_close(a, b, rtol=0, atol=0)
    print("CPU replay reproducible. This check does not estimate puzzle accuracy.")

