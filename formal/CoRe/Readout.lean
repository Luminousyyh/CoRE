import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic

/-! Distribution-free readout identities and dwell probabilities for a finite horizon.
The path space and all probability laws are arbitrary. One-based ticks are used.
-/

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

noncomputable section

namespace CoRe.Readout

/-- A pair ends at tick `t` only when both logits are strictly positive. -/
def PairAt (q : ℕ → ℝ) (T t : ℕ) : Prop :=
  2 ≤ t ∧ t ≤ T ∧ 0 < q (t - 1) ∧ 0 < q t

/-- `none` is the untriggered/infinite time of the capped experiment. -/
def firstCommit (q : ℕ → ℝ) (T : ℕ) : Option ℕ := by
  classical
  exact if h : ∃ t, PairAt q T t then some (Nat.find h) else none

theorem firstCommit_eq_some {q : ℕ → ℝ} {T t : ℕ} :
    firstCommit q T = some t ↔ PairAt q T t ∧ ∀ s < t, ¬ PairAt q T s := by
  classical
  by_cases h : ∃ t, PairAt q T t
  · simp only [firstCommit, dif_pos h, Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨Nat.find_spec h, fun s hs ↦ Nat.find_min h hs⟩
    · rintro ⟨ht, hmin⟩
      exact le_antisymm (Nat.find_min' h ht)
        (le_of_not_gt fun hlt ↦ hmin _ hlt (Nat.find_spec h))
  · simp only [firstCommit, dif_neg h, reduceCtorEq, false_iff, not_and]
    exact fun ht ↦ (h ⟨t, ht⟩).elim

theorem firstCommit_eq_none {q : ℕ → ℝ} {T : ℕ} :
    firstCommit q T = none ↔ ∀ t, ¬ PairAt q T t := by
  classical
  by_cases h : ∃ t, PairAt q T t <;> simp [firstCommit, h, ← not_exists]

def readStep (q : ℕ → ℝ) (T : ℕ) : ℕ := (firstCommit q T).getD T

theorem readStep_le (q : ℕ → ℝ) (T : ℕ) : readStep q T ≤ T := by
  cases h : firstCommit q T with
  | none => simp [readStep, h]
  | some t => simpa [readStep, h] using (firstCommit_eq_some.mp h).1.2.1

def bit (c : Bool) : ℤ := if c then 1 else 0

def rescue (C : ℕ → Bool) (q : ℕ → ℝ) (T : ℕ) : ℤ :=
  bit ((firstCommit q T).isSome && C (readStep q T) && !C T)

def harm (C : ℕ → Bool) (q : ℕ → ℝ) (T : ℕ) : ℤ :=
  bit ((firstCommit q T).isSome && !C (readStep q T) && C T)

/-- No joint-law restriction on the logits and correctness. -/
theorem commit_identity (C : ℕ → Bool) (q : ℕ → ℝ) (T : ℕ) :
    bit (C (readStep q T)) - bit (C T) =
      (if (firstCommit q T).isSome then bit (C (readStep q T)) - bit (C T) else 0) ∧
    bit (C (readStep q T)) - bit (C T) = rescue C q T - harm C q T ∧
    rescue C q T * harm C q T = 0 := by
  cases h : firstCommit q T with
  | none => simp [readStep, rescue, harm, h, bit]
  | some t =>
    cases hr : C t <;> cases hf : C T <;> norm_num [hr, hf, readStep, rescue, harm, bit, h]

theorem commit_at_endpoint {C : ℕ → Bool} {q : ℕ → ℝ} {T : ℕ}
    (h : firstCommit q T = some T) :
    (firstCommit q T).isSome = true ∧ readStep q T = T ∧
      rescue C q T = 0 ∧ harm C q T = 0 := by
  cases hc : C T <;> simp [h, readStep, rescue, harm, bit, hc]

theorem oracle_no_harm {C : ℕ → Bool} {q : ℕ → ℝ} (T : ℕ)
    (oracle : ∀ t, 0 < q t ↔ C t = true) :
    harm C q T = 0 ∧ bit (C T) ≤ bit (C (readStep q T)) := by
  cases h : firstCommit q T with
  | none => simp [readStep, harm, h, bit]
  | some t =>
    have ht := (oracle t).mp (firstCommit_eq_some.mp h).1.2.2.2
    cases hc : C T <;> simp [readStep, harm, h, bit, ht, hc]

/-- `S ≥ t`; this includes the case where the rule never commits. -/
def uncommittedBefore (q : ℕ → ℝ) (T t : ℕ) : Prop :=
  ∀ s, firstCommit q T = some s → t ≤ s

theorem uncommittedBefore_iff {q : ℕ → ℝ} {T t : ℕ} (ht : t ≤ T) :
    uncommittedBefore q T t ↔ t ≤ readStep q T := by
  cases h : firstCommit q T with
  | none => simp [uncommittedBefore, readStep, h, ht]
  | some t' => simp [uncommittedBefore, readStep, h]

/-- The integral of a finite count is the sum of its event probabilities. -/
theorem expected_count {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (I : Finset ι) (E : ι → Set Ω) (hE : ∀ i ∈ I, MeasurableSet (E i)) :
    (∫ w, ∑ i ∈ I, (E i).indicator (fun _ ↦ (1 : ℝ)) w ∂μ) =
      ∑ i ∈ I, μ.real (E i) := by
  rw [integral_finsetSum I (fun i hi ↦ (integrable_const (1 : ℝ)).indicator (hE i hi))]
  exact Finset.sum_congr rfl fun i hi ↦ integral_indicator_one (hE i hi)

theorem sum_ticks_eq (r T : ℕ) (hr : r ≤ T) :
    (∑ j ∈ Finset.range T, (if j < r then (1 : ℝ) else 0)) = (r : ℝ) := by
  rw [Finset.sum_boole]
  have : (Finset.range T).filter (fun j ↦ j < r) = Finset.range r := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h ↦ ⟨lt_of_lt_of_le h hr, h⟩⟩
  simp [this]

theorem expected_readStep {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (q : Ω → ℕ → ℝ) (T : ℕ)
    (hm : ∀ j < T, MeasurableSet {w | uncommittedBefore (q w) T (j+1)}) :
    (∫ w, (readStep (q w) T : ℝ) ∂μ) =
      ∑ j ∈ Finset.range T, μ.real {w | uncommittedBefore (q w) T (j+1)} := by
  classical
  rw [← expected_count μ (Finset.range T) _ (fun j hj ↦ hm j (Finset.mem_range.mp hj))]
  apply integral_congr_ae
  filter_upwards with w
  rw [← sum_ticks_eq _ T (readStep_le (q w) T)]
  apply Finset.sum_congr rfl
  intro j hj
  have ht : j+1 ≤ T := Finset.mem_range.mp hj
  simp [Set.indicator, uncommittedBefore_iff ht]

/-- Index zero denotes the paper's chain 1. -/
theorem single_eq_expected_count_div_of_equal_marginals {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {K : ℕ} (hK : 0 < K)
    (E : Fin K → Set Ω) (hE : ∀ i, MeasurableSet (E i))
    (same : ∀ i, μ.real (E i) = μ.real (E ⟨0,hK⟩)) :
    μ.real (E ⟨0,hK⟩) =
      (∫ w, ∑ i, (E i).indicator (fun _ ↦ (1 : ℝ)) w ∂μ) / K := by
  rw [expected_count μ _ E (fun i _ ↦ hE i)]
  simp_rw [same]
  simp [nsmul_eq_mul, hK.ne', mul_div_cancel_left₀]

/-- A symmetric law of the pool and a permutation-equivariant read-time rule
give equal post-read marginals even when the read rule inspects the whole pool. -/
theorem equal_marginals_of_equivariant_rule {A : Type*} [MeasurableSpace A] {K : ℕ}
    (μ : Measure (Fin K → A)) (C : A → ℕ → Bool) (ρ : (Fin K → A) → Fin K → ℕ)
    (symmLaw : ∀ σ : Equiv.Perm (Fin K), MeasurePreserving (fun w i ↦ w (σ i)) μ μ)
    (equivRule : ∀ (σ : Equiv.Perm (Fin K)) w i, ρ (fun j ↦ w (σ j)) i = ρ w (σ i))
    (hm : ∀ i, MeasurableSet {w : Fin K → A | C (w i) (ρ w i) = true}) (i j : Fin K) :
    μ.real {w : Fin K → A | C (w i) (ρ w i) = true} =
      μ.real {w : Fin K → A | C (w j) (ρ w j) = true} := by
  classical
  let σ := Equiv.swap i j
  have hp := (symmLaw σ).measure_preimage (hm i).nullMeasurableSet
  have he : (fun (w : Fin K → A) k ↦ w (σ k)) ⁻¹' {w | C (w i) (ρ w i) = true} =
      {w | C (w j) (ρ w j) = true} := by
    ext w
    simp [σ, equivRule]
  exact congrArg ENNReal.toReal (he ▸ hp).symm

/-- A deterministic, label-free index-dependent rule on exchangeable identical paths.
`ρ₀=1, ρ₁=2`, and each path is right at tick 1 and wrong at tick 2. -/
theorem unequal_read_counterexample :
    let path : Fin 2 → ℕ → Bool := fun _ t ↦ decide (t = 1)
    let ρ : Fin 2 → ℕ := fun i ↦ i.val + 1
    (∀ (σ : Equiv.Perm (Fin 2)) i, path (σ i) = path i) ∧
    (if path 0 (ρ 0) then (1 : ℝ) else 0) = 1 ∧
    (∑ i, if path i (ρ i) then (1 : ℝ) else 0) / 2 = 1 / 2 := by
  norm_num [Fin.sum_univ_two]


section Dwell

variable {Ω V : Type*}

/-- The first hit is taken on the uninterrupted path, including its one-based origin. -/
def firstHitEvent (C : Ω → ℕ → Bool) (t : ℕ) : Set Ω :=
  {w | 1 ≤ t ∧ C w t = true ∧ ∀ s, 1 ≤ s → s < t → C w s = false}

def stayEvent (C : Ω → ℕ → Bool) (t n : ℕ) : Set Ω :=
  {w | ∀ j < n, C w (t+j+1) = true}

/-- With an ideal head the slot continues past a correct tick precisely when vetoed. -/
def aliveAt (C : Ω → ℕ → Bool) (veto : ℕ → Set V) (t : ℕ) (z : Ω × V) : Prop :=
  ∀ s, 1 ≤ s → s < t → C z.1 s = true → z.2 ∈ veto s

/-- An in-residency correct run of at least `n+1` ticks beginning at `t`.
The terminal tick is observed before its halt decision. -/
def dwellTail (C : Ω → ℕ → Bool) (veto : ℕ → Set V) (T t n : ℕ) : Set (Ω × V) :=
  {z | t+n ≤ T ∧ aliveAt C veto (t+n) z ∧ ∀ j ≤ n, C z.1 (t+j) = true}

theorem hit_inter_dwell_eq_rectangle (C : Ω → ℕ → Bool) (veto : ℕ → Set V)
    (T t n : ℕ) (cap : t+n ≤ T) :
    ((firstHitEvent C t) ×ˢ (Set.univ : Set V)) ∩ dwellTail C veto T t n =
      (firstHitEvent C t ∩ stayEvent C t n) ×ˢ (⋂ s ∈ Finset.Ico t (t+n), veto s) := by
  ext ⟨w,v⟩
  simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true, Set.mem_iInter,
    Finset.mem_Ico, dwellTail, Set.mem_ofPred_eq, stayEvent, aliveAt]
  constructor
  · rintro ⟨hit, _, halt, correct⟩
    refine ⟨⟨hit, fun j hj ↦ ?_⟩, fun s hs ↦ ?_⟩
    · simpa [Nat.add_assoc] using correct (j+1) (by omega)
    · apply halt s (le_trans hit.1 hs.1) hs.2
      simpa [Nat.add_sub_of_le hs.1] using correct (s-t) (by omega)
  · rintro ⟨⟨hit, stay⟩, gates⟩
    refine ⟨hit, cap, ?_, ?_⟩
    · intro s hs hst hc
      by_cases h : s < t
      · exact (Bool.noConfusion ((hit.2.2 s hs h).symm.trans hc))
      · exact gates s ⟨by omega, hst⟩
    · intro j hj
      cases j with
      | zero => simpa using hit.2.1
      | succ k => simpa [Nat.add_assoc] using stay k (by omega)

variable [MeasurableSpace Ω] [MeasurableSpace V]

/-- Ordinary event conditioning, written as the ratio with a positive denominator. -/
def given (μ : Measure Ω) (E H : Set Ω) : ℝ := μ.real (H ∩ E) / μ.real H

theorem given_le_one (μ : Measure Ω) [IsProbabilityMeasure μ] (E H : Set Ω)
    (hH : 0 < μ.real H) : given μ E H ≤ 1 := by
  simpa [given, div_le_iff₀ hH] using (measureReal_mono (μ := μ) (inter_subset_left : H ∩ E ⊆ H))

/-- The path and the complete veto stream are independent, and different veto
decisions are independent. Neither space is required to have finite support. -/
theorem dwell_product (μ : Measure Ω) (ν : Measure V)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (C : Ω → ℕ → Bool) (veto : ℕ → Set V) (hm : ∀ s, MeasurableSet (veto s))
    (ind : iIndepSet veto ν) (T t n : ℕ) (cap : t+n ≤ T)
    (_hH : 0 < μ.real (firstHitEvent C t)) :
    given (μ.prod ν) (dwellTail C veto T t n) ((firstHitEvent C t) ×ˢ (Set.univ : Set V)) =
      (∏ s ∈ Finset.Ico t (t+n), ν.real (veto s)) * given μ (stayEvent C t n) (firstHitEvent C t) := by
  rw [given, hit_inter_dwell_eq_rectangle C veto T t n cap, measureReal_prod_prod,
    measureReal_prod_prod, probReal_univ, mul_one]
  have fact := (iIndepSet_iff_meas_biInter hm).mp ind (Finset.Ico t (t+n))
  have hr := congrArg ENNReal.toReal fact
  simp only [ENNReal.toReal_prod] at hr
  change ν.real _ = ∏ s ∈ Finset.Ico t (t+n), ν.real (veto s) at hr
  rw [hr]
  unfold given Measure.real
  ring

theorem dwell_product_upper_and_equality (μ : Measure Ω) (ν : Measure V)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (C : Ω → ℕ → Bool) (veto : ℕ → Set V) (hm : ∀ s, MeasurableSet (veto s))
    (ind : iIndepSet veto ν) (T t n : ℕ) (cap : t+n ≤ T)
    (hit : 0 < μ.real (firstHitEvent C t)) :
    let P := ∏ s ∈ Finset.Ico t (t+n), ν.real (veto s)
    let D := given (μ.prod ν) (dwellTail C veto T t n) ((firstHitEvent C t) ×ˢ (Set.univ : Set V))
    D ≤ P ∧ (0 < P → (D = P ↔ given μ (stayEvent C t n) (firstHitEvent C t) = 1)) := by
  dsimp only
  rw [dwell_product μ ν C veto hm ind T t n cap hit]
  have hP : 0 ≤ ∏ s ∈ Finset.Ico t (t+n), ν.real (veto s) :=
    Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg
  have hs := given_le_one μ (stayEvent C t n) (firstHitEvent C t) hit
  constructor
  · nlinarith
  · intro p
    constructor
    · intro he
      nlinarith
    · simp +contextual

theorem dwell_product_of_absorption (μ : Measure Ω) (ν : Measure V)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (C : Ω → ℕ → Bool) (veto : ℕ → Set V) (hm : ∀ s, MeasurableSet (veto s))
    (ind : iIndepSet veto ν) (T t n : ℕ) (cap : t+n ≤ T)
    (hit : 0 < μ.real (firstHitEvent C t))
    (absorbs : firstHitEvent C t ⊆ stayEvent C t n) :
    given (μ.prod ν) (dwellTail C veto T t n) ((firstHitEvent C t) ×ˢ (Set.univ : Set V)) =
      ∏ s ∈ Finset.Ico t (t+n), ν.real (veto s) := by
  rw [dwell_product μ ν C veto hm ind T t n cap hit, given, inter_eq_left.mpr absorbs,
    div_self hit.ne', mul_one]

/-- A veto at the hit can preserve residency at tick 2 even though correctness is lost. -/
theorem nonabsorbing_dwell_example :
    let C : Unit → ℕ → Bool := fun _ s ↦ decide (s = 1)
    let veto : ℕ → Set Unit := fun _ ↦ univ
    () ∈ firstHitEvent C 1 ∧ aliveAt C veto 2 ((),()) ∧ ((),()) ∉ dwellTail C veto 2 1 1 := by
  dsimp [firstHitEvent, aliveAt, dwellTail]
  simp
  exact ⟨by omega, 1, by omega, by omega⟩

end Dwell

end CoRe.Readout

