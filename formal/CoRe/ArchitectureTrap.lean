import CoRe.Architecture

noncomputable section
open Finset Set
namespace CoRe.Architecture
variable {P I : Type*} [Fintype P] [Fintype I] [DecidableEq P] [DecidableEq I]
local notation "Row" => EuclideanSpace ℝ I
local notation "Tensor" => EuclideanSpace ℝ (P × I)

private theorem continuous_join {α : Type*} [Fintype α] [DecidableEq α] :
    Continuous (fun p : EuclideanSpace ℝ α × EuclideanSpace ℝ α => join p.1 p.2) :=
  ((embed Sum.inl).continuous.comp continuous_fst).add ((embed Sum.inr).continuous.comp continuous_snd)

theorem continuous_post (f : Tensor → Tensor) (hf : Continuous f) (e : Tensor) (n : ℕ) :
    Continuous (post f e n) := by
  have lo : Continuous (lowStep f e) :=
    continuous_join.comp (high.continuous.prodMk (hf.comp ((low.continuous.add high.continuous).add_const e)))
  have up : Continuous (highStep f) :=
    continuous_join.comp ((hf.comp (high.continuous.add low.continuous)).prodMk low.continuous)
  exact up.comp (lo.iterate n)

private def assemble (v : (P ⊕ P) → Row) : S (P × I) :=
  join (∑ a : P, embed (fun i => (a,i)) (v (Sum.inl a)))
    (∑ a : P, embed (fun i => (a,i)) (v (Sum.inr a)))

private theorem continuous_assemble : Continuous (assemble (P := P) (I := I)) := by
  have band (g : P → P ⊕ P) : Continuous (fun v : (P ⊕ P) → Row =>
      ∑ a : P, embed (fun i => (a,i)) (v (g a))) := by
    apply continuous_finsetSum
    intro a _
    exact (embed (fun i => (a,i))).continuous.comp (continuous_apply (g a))
  exact continuous_join.comp ((band Sum.inl).prodMk (band Sum.inr))

/-- A single compact set traps the actual complete supervision step for all
positive cycle counts, all incoming states, all noise matrices, and all draws. -/
theorem actual_trap {d ε : ℝ} (hd : 0 < d) (he : 0 < ε)
    (f : Tensor → Tensor) (hf : Continuous f) (e : Tensor) (n : ℕ) :
    ∃ K : Set (S (P × I)), IsCompact K ∧
      ∀ (WH WL : Matrix I I ℝ) (r : ℕ) (s : S (P × I)) (ξ : Joint.Noise (r+1) ((P × I) ⊕ (P × I))),
      step d ε WH WL f e n (r+1) (s,ξ) ∈ K := by
  obtain ⟨K,hK,mem⟩ := Dynamics.compact_trap hd he ((continuous_post f hf e n).comp continuous_assemble)
  refine ⟨K,hK,?_⟩
  intro WH WL r s ξ
  let x := Chain.run (fun _ => cycle d ε WH WL f e n) (Joint.stageNoise (r+1)) r (s,ξ)
  let η := Joint.stageNoise (r+1) r ξ
  let raw (W : Matrix I I ℝ) (z θ : Tensor) (a : P) :=
    Differential.rawInjection Differential.hadamard (Differential.rowMatrix W)
      (select (fun i => (a,i)) z,select (fun i => (a,i)) θ)
  exact mem (Sum.elim (raw WH (high x) (high η)) (raw WL (low x) (low η)))

private theorem continuous_raw {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : E →L[ℝ] E →L[ℝ] E) (W : E →L[ℝ] E) : Continuous (Differential.rawInjection m W) :=
  continuous_fst.add ((m.continuous.comp continuous_snd).clm_apply (W.continuous.comp continuous_fst))

theorem continuous_cycle {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) (WH WL : Matrix I I ℝ)
    (f : Tensor → Tensor) (hf : Continuous f) (e : Tensor) (n : ℕ) :
    Continuous (cycle d ε WH WL f e n) := by
  have row (W : Matrix I I ℝ) : Continuous (rows (P := P) d ε W) := by
    unfold rows
    apply continuous_finsetSum
    intro a _
    let pick : Tensor →L[ℝ] Row := select (fun i => (a,i))
    have pair : Continuous (fun p : Tensor × Tensor => (pick p.1,pick p.2)) :=
      (pick.continuous.comp continuous_fst).prodMk (pick.continuous.comp continuous_snd)
    have raw := continuous_raw (E := Row) Differential.hadamard (Differential.rowMatrix W)
    exact (embed (fun i : I => (a,i))).continuous.comp ((Dynamics.continuous_rms hd he).comp (raw.comp pair))
  have side (L : S (P × I) →L[ℝ] Tensor) (W : Matrix I I ℝ) :
      Continuous (fun p : S (P × I) × S (P × I) => rows d ε W (L p.1,L p.2)) :=
    (row W).comp ((L.continuous.comp continuous_fst).prodMk (L.continuous.comp continuous_snd))
  exact (continuous_post f hf e n).comp (continuous_join.comp ((side high WH).prodMk (side low WL)))

/-- Joint continuity supplies the measurability and fixed-noise continuity
hypotheses of the Feller and invariant-law theorems for this step. -/
theorem continuous_step {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) (WH WL : Matrix I I ℝ)
    (f : Tensor → Tensor) (hf : Continuous f) (e : Tensor) (n r : ℕ) :
    Continuous (step d ε WH WL f e n r) := by
  have run (k : ℕ) : Continuous (Chain.run (fun _ => cycle d ε WH WL f e n) (Joint.stageNoise r) k) := by
    induction k with
    | zero => exact continuous_fst
    | succ k ih =>
      exact (continuous_cycle hd he WH WL f hf e n).comp
        (ih.prodMk ((Joint.stageNoise r k).continuous.comp continuous_snd))
  exact run r

end CoRe.Architecture
