import Mathlib.Probability.StrongLaw
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic

/-! Renewal rewards use zero-based cycle and time indices. A length of one
contributes its reward at index zero. Inverse clocks count completed cycles. -/
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology BigOperators ProbabilityTheory

namespace CoRe.Occupation

def clock (length : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ range n, length i

def completed (length : ℕ → ℕ) (u : ℕ) : ℕ :=
  Nat.findGreatest (fun n => clock length n ≤ u) u

theorem clock_ge (length : ℕ → ℕ) (h : ∀ i, 1 ≤ length i) (n : ℕ) :
    n ≤ clock length n := by
  induction n with
  | zero => simp [clock]
  | succ n ih => simpa [clock, sum_range_succ] using Nat.add_le_add ih (h n)

theorem clock_completed_le (length : ℕ → ℕ) (u : ℕ) :
    clock length (completed length u) ≤ u :=
  Nat.findGreatest_spec (P := fun n => clock length n ≤ u) (m := 0) (Nat.zero_le u) (by simp [clock])

theorem lt_clock_next (length : ℕ → ℕ) (h : ∀ i, 1 ≤ length i) (u : ℕ) :
    u < clock length (completed length u + 1) := by
  by_contra! hle
  have hb := (clock_ge length h _).trans hle
  exact (Nat.not_succ_le_self _) (Nat.le_findGreatest hb hle : _ ≤ completed length u)

theorem completed_tendsto (length : ℕ → ℕ) (h : ∀ i, 1 ≤ length i) :
    Tendsto (completed length) atTop atTop := by
  refine tendsto_atTop.2 fun k => eventually_atTop.2 ⟨clock length k, fun u hu => ?_⟩
  exact Nat.le_findGreatest ((clock_ge _ h _).trans hu) hu

theorem completed_rate {length : ℕ → ℕ} {H : ℕ} {m : ℝ}
    (hp : ∀ i, 1 ≤ length i) (hb : ∀ i, length i ≤ H) (hm : m ≠ 0)
    (hl : Tendsto (fun n : ℕ => (clock length n : ℝ) / n) atTop (𝓝 m)) :
    Tendsto (fun u : ℕ => (completed length u : ℝ) / u) atTop (𝓝 (1 / m)) := by
  let c := completed length
  have hc := completed_tendsto length hp
  have hh : Tendsto (fun u : ℕ => ((clock length (c u) : ℕ) : ℝ) / u) atTop (𝓝 1) := by
    have hlo : Tendsto (fun u : ℕ => 1 - (H : ℝ) / u) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (H : ℝ))
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
    · filter_upwards [eventually_ge_atTop 1] with u hu
      have hu' : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
      have hnext := lt_clock_next length hp u
      change u < clock length (c u + 1) at hnext
      have hstep : clock length (c u + 1) = clock length (c u) + length (c u) := sum_range_succ _ _
      rw [hstep] at hnext
      have hclock : (u : ℝ) ≤ (clock length (c u) : ℝ) + H := by
        exact_mod_cast (show u ≤ clock length (c u) + H from hnext.le.trans (Nat.add_le_add_left (hb _) _))
      rw [le_div_iff₀ hu', sub_mul, div_mul_cancel₀ _ hu'.ne']
      linarith
    · filter_upwards [eventually_ge_atTop 1] with u hu
      have hu' : (0 : ℝ) < u := by exact_mod_cast (show 0 < u by omega)
      simpa [div_le_iff₀ hu'] using (show ((clock length (c u) : ℕ) : ℝ) ≤ u by exact_mod_cast clock_completed_le length u)
  apply (hh.div (hl.comp hc) hm).congr'
  filter_upwards [hc.eventually_ge_atTop 1, eventually_ge_atTop 1] with u hcu hu
  have hc' : (c u : ℝ) ≠ 0 := by exact_mod_cast (show c u ≠ 0 by change 1 ≤ c u at hcu; omega)
  have hclock' : (clock length (c u) : ℝ) ≠ 0 := by
    exact_mod_cast (show clock length (c u) ≠ 0 by have := clock_ge length hp (c u); change 1 ≤ c u at hcu; omega)
  change (clock length (c u) : ℝ) / u / ((clock length (c u) : ℝ) / c u) = (c u : ℝ) / u
  have hu' : (u : ℝ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
  field_simp

def cycleSum (length : ℕ → ℕ) (r : ℕ → ℕ → ℝ) (i : ℕ) : ℝ :=
  ∑ t ∈ range (length i), r i t

/-- Sum of every processed reward through update count u, including the
elapsed steps in the current, possibly unfinished, cycle. -/
def physicalSum (length : ℕ → ℕ) (r : ℕ → ℕ → ℝ) (u : ℕ) : ℝ :=
  let c := completed length u
  (∑ i ∈ range c, cycleSum length r i) +
    ∑ t ∈ range (u - clock length c), r c t

theorem physical_sandwich (length : ℕ → ℕ) (hp : ∀ i, 1 ≤ length i)
    (r : ℕ → ℕ → ℝ) (hr : ∀ i t, 0 ≤ r i t) (u : ℕ) :
    (∑ i ∈ range (completed length u), cycleSum length r i) ≤ physicalSum length r u ∧
    physicalSum length r u ≤ ∑ i ∈ range (completed length u + 1), cycleSum length r i := by
  let c := completed length u
  have hnext := lt_clock_next length hp u
  change u < clock length (c + 1) at hnext
  have hstep : clock length (c + 1) = clock length c + length c := sum_range_succ _ _
  rw [hstep] at hnext
  have hrest : u - clock length c ≤ length c := by omega
  constructor
  · apply le_add_of_nonneg_right (sum_nonneg fun t _ => hr c t)
  · rw [sum_range_succ]
    exact add_le_add_right (sum_le_sum_of_subset_of_nonneg (range_mono hrest) (fun t _ _ => hr c t)) _

theorem physical_limit_nonneg {length : ℕ → ℕ} (hp : ∀ i, 1 ≤ length i)
    {r : ℕ → ℕ → ℝ} (hr : ∀ i t, 0 ≤ r i t) {m a : ℝ}
    (hcount : Tendsto (fun u : ℕ => (completed length u : ℝ) / u) atTop (𝓝 a))
    (hcycle : Tendsto (fun n : ℕ => (∑ i ∈ range n, cycleSum length r i) / n) atTop (𝓝 m)) :
    Tendsto (fun u : ℕ => physicalSum length r u / u) atTop (𝓝 (m * a)) := by
  let c := completed length
  have hc := completed_tendsto length hp
  have hratio : Tendsto (fun u : ℕ => ((c u + 1 : ℕ) : ℝ) / u) atTop (𝓝 a) := by
    have h := hcount.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ))
    simpa [c, Nat.cast_add, add_div] using h
  have rescale (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
      (hk' : Tendsto (fun u : ℕ => (k u : ℝ) / u) atTop (𝓝 a)) :
      Tendsto (fun u : ℕ => (∑ i ∈ range (k u), cycleSum length r i) / u) atTop (𝓝 (m * a)) := by
    apply ((hcycle.comp hk).mul hk').congr'
    filter_upwards [hk.eventually_ge_atTop 1] with u hu
    have hku : (k u : ℝ) ≠ 0 := by exact_mod_cast (show k u ≠ 0 by omega)
    change _ / (k u : ℝ) * (_ / _) = _
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (rescale c hc hcount)
    (rescale (fun u => c u + 1) ((tendsto_add_atTop_nat 1).comp hc) hratio)
  · exact Eventually.of_forall fun u => div_le_div_of_nonneg_right (physical_sandwich length hp r hr u).1 (Nat.cast_nonneg _)
  · exact Eventually.of_forall fun u => div_le_div_of_nonneg_right (physical_sandwich length hp r hr u).2 (Nat.cast_nonneg _)

section Probability
variable {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem iid_mean (X : ℕ → Ω → A) (hi : ∀ ⦃i j : ℕ⦄, i ≠ j → IndepFun (X i) (X j) μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ) (f : A → ℝ) (hf : Measurable f)
    (hfint : Integrable (f ∘ X 0) μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ range n, f (X i ω)) / n) atTop
      (𝓝 (∫ ω, f (X 0 ω) ∂μ)) :=
  strong_law_ae_real (fun n => f ∘ X n) hfint
    (fun _ _ hij => (hi hij).comp hf hf) (fun i => (hd i).comp hf)

def rewardPart (length : A → ℕ) (r : A → ℕ → ℝ) (x : A) : ℝ :=
  ∑ t ∈ range (length x), max (r x t) 0

/-- Strong renewal–reward law at every update count, for signed integrable
cycle rewards. Positive and negative variation are integrated separately.
The joint law within a cycle is arbitrary. -/
theorem renewal_reward_ae (X : ℕ → Ω → A) (hi : ∀ ⦃i j : ℕ⦄, i ≠ j → IndepFun (X i) (X j) μ)
    (hd : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (length : A → ℕ) {H : ℕ} (hp : ∀ x, 1 ≤ length x) (hb : ∀ x, length x ≤ H)
    (r : A → ℕ → ℝ) (hl : Measurable (fun x => (length x : ℝ)))
    (hli : Integrable (fun ω => (length (X 0 ω) : ℝ)) μ)
    (hpos : Measurable (rewardPart length r))
    (hneg : Measurable (rewardPart length (fun x t => -r x t)))
    (hpi : Integrable (fun ω => rewardPart length r (X 0 ω)) μ)
    (hni : Integrable (fun ω => rewardPart length (fun x t => -r x t) (X 0 ω)) μ) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun u : ℕ => (completed (fun i => length (X i ω)) u : ℝ) / u) atTop
        (𝓝 (1 / ∫ z, (length (X 0 z) : ℝ) ∂μ)) ∧
      Tendsto (fun u : ℕ => physicalSum (fun i => length (X i ω))
        (fun i t => r (X i ω) t) u / u) atTop
        (𝓝 ((∫ z, ∑ t ∈ range (length (X 0 z)), r (X 0 z) t ∂μ) /
          ∫ z, (length (X 0 z) : ℝ) ∂μ)) := by
  let l := fun x => (length x : ℝ)
  let p := rewardPart length r
  let q := rewardPart length (fun x t => -r x t)
  have hm : (∫ z, l (X 0 z) ∂μ) ≠ 0 := by
    have h1 : (1 : ℝ) ≤ ∫ z, l (X 0 z) ∂μ := by
      calc
        1 = ∫ _ : Ω, (1 : ℝ) ∂μ := by simp
        _ ≤ _ := integral_mono (integrable_const (1 : ℝ)) hli (fun z => by
          change (1 : ℝ) ≤ (length (X 0 z) : ℝ)
          exact_mod_cast hp (X 0 z))
    linarith
  have hsub (x : A) : p x - q x = ∑ t ∈ range (length x), r x t := by
    dsimp [p, q, rewardPart]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun t _ => by rcases le_total (r x t) 0 with h | h <;> simp [h]
  have hmean : (∫ z, p (X 0 z) ∂μ) - (∫ z, q (X 0 z) ∂μ) =
      ∫ z, ∑ t ∈ range (length (X 0 z)), r (X 0 z) t ∂μ := by
    rw [← integral_sub hpi hni]
    exact integral_congr_ae (Eventually.of_forall fun z => hsub _)
  filter_upwards [iid_mean X hi hd l hl hli, iid_mean X hi hd p hpos hpi,
    iid_mean X hi hd q hneg hni] with ω hL hP hQ
  let len := fun i => length (X i ω)
  have hC := completed_rate (length := len) (fun i => hp _) (fun i => hb _) hm
    (by simpa [clock, len, l] using hL)
  refine ⟨hC, ?_⟩
  have hP' := physical_limit_nonneg (length := len) (fun i => hp _)
    (r := fun i t => max (r (X i ω) t) 0) (fun _ _ => le_max_right ..) hC hP
  have hQ' := physical_limit_nonneg (length := len) (fun i => hp _)
    (r := fun i t => max (-r (X i ω) t) 0) (fun _ _ => le_max_right ..) hC hQ
  have hlim := hP'.sub hQ'
  rw [← sub_mul, hmean, mul_one_div] at hlim
  apply hlim.congr fun u => ?_
  simp only [← sub_div]
  congr 1
  unfold physicalSum
  simp only
  rw [add_sub_add_comm, ← sum_sub_distrib, ← sum_sub_distrib]
  congr 1
  · exact sum_congr rfl fun i _ => hsub _
  · apply sum_congr rfl
    intro t ht
    rcases le_total (r (X (completed len u) ω) t) 0 with h | h <;>
      simp [h] <;> linarith

end Probability

/-- Number of cycles first processed by update count u. -/
def started (length : ℕ → ℕ) (u : ℕ) : ℕ :=
  completed length u + if clock length (completed length u) < u then 1 else 0

theorem started_rate {length : ℕ → ℕ} {a : ℝ}
    (h : Tendsto (fun u : ℕ => (completed length u : ℝ) / u) atTop (𝓝 a)) :
    Tendsto (fun u : ℕ => (started length u : ℝ) / u) atTop (𝓝 a) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h
    (by simpa using h.add (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)))
  · exact Eventually.of_forall fun u => by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact_mod_cast (show completed length u ≤ started length u by unfold started; omega)
  · exact Eventually.of_forall fun u => by
      rw [← one_div, ← add_div]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      unfold started
      split_ifs <;> push_cast <;> linarith

/-- Finite slot aggregation, valid without independence between slots. -/
theorem batch_exposure_rate_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (B N : ℕ) (D : ℝ) (length : Fin B → Ω → ℕ → ℕ)
    (h : ∀ b, ∀ᵐ ω ∂μ, Tendsto (fun u : ℕ => (completed (length b ω) u : ℝ) / u)
      atTop (𝓝 (1 / D))) :
    ∀ᵐ ω ∂μ, Tendsto (fun u : ℕ => (∑ b, (started (length b ω) u : ℝ)) / (N * (u : ℝ)))
      atTop (𝓝 ((B : ℝ) / (N * D))) := by
  filter_upwards [ae_all_iff.2 h] with ω hω
  have hs := tendsto_finsetSum (Finset.univ : Finset (Fin B)) (fun b _ => started_rate (hω b))
  have ht := hs.div_const (N : ℝ)
  simpa [← sum_div, ← mul_sum, div_mul_eq_div_div, div_right_comm, div_eq_mul_inv,
    mul_comm, mul_left_comm, mul_assoc] using ht

def tailWeight (s : Finset ℕ) (w : ℕ → ℝ) (d : ℕ) : ℝ :=
  (∑ i ∈ s.filter (d ≤ ·), w i) / ∑ i ∈ s, w i

def cutCovariance (s : Finset ℕ) (a b : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ i ∈ s.filter (¬d ≤ ·), ∑ j ∈ s.filter (d ≤ ·), (a i * b j - b i * a j)

/-- Cross-cut expansion of the numerator of the weighted covariance with a
tail indicator. The formula also applies at points of zero survival. -/
theorem cutCovariance_eq (s : Finset ℕ) (a b : ℕ → ℝ) (d : ℕ) :
    cutCovariance s a b d = (∑ i ∈ s, a i) * (∑ j ∈ s.filter (d ≤ ·), b j) -
      (∑ i ∈ s, b i) * (∑ j ∈ s.filter (d ≤ ·), a j) := by
  unfold cutCovariance
  simp_rw [sum_sub_distrib, ← mul_sum, ← sum_mul]
  rw [← sum_filter_add_sum_filter_not s (d ≤ ·) a, ← sum_filter_add_sum_filter_not s (d ≤ ·) b]
  ring

theorem normalized_tail_ge (s : Finset ℕ) (a b : ℕ → ℝ) (d : ℕ)
    (ha : 0 < ∑ i ∈ s, a i) (hb : 0 < ∑ i ∈ s, b i)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i < d → d ≤ j → b i * a j ≤ a i * b j) :
    tailWeight s a d ≤ tailWeight s b d := by
  have hc : 0 ≤ cutCovariance s a b d :=
    sum_nonneg fun i hi => sum_nonneg fun j hj => sub_nonneg.2
      (ho i (mem_filter.1 hi).1 j (mem_filter.1 hj).1 (lt_of_not_ge (mem_filter.1 hi).2) (mem_filter.1 hj).2)
  rw [cutCovariance_eq] at hc
  exact (div_le_div_iff₀ ha hb).2 (by linarith)

/-- Equality in a nontrivial cut makes all its nonnegative pairwise gaps zero. -/
theorem equality_on_cut (s : Finset ℕ) (a b : ℕ → ℝ) (d : ℕ)
    (ha : 0 < ∑ i ∈ s, a i) (hb : 0 < ∑ i ∈ s, b i)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i < d → d ≤ j → b i * a j ≤ a i * b j)
    (he : tailWeight s a d = tailWeight s b d) :
    ∀ i ∈ s, ∀ j ∈ s, i < d → d ≤ j → b i * a j = a i * b j := by
  have he' := (div_eq_div_iff ha.ne' hb.ne').1 he
  have hz : cutCovariance s a b d = 0 := by rw [cutCovariance_eq]; linarith
  let lo := s.filter (¬d ≤ ·)
  let hi := s.filter (d ≤ ·)
  have hnon : ∀ i ∈ lo, ∀ j ∈ hi, 0 ≤ a i * b j - b i * a j := by
    intro i hi' j hj'
    exact sub_nonneg.2 (ho i (mem_filter.1 hi').1 j (mem_filter.1 hj').1
      (lt_of_not_ge (mem_filter.1 hi').2) (mem_filter.1 hj').2)
  have hzero := (sum_eq_zero_iff_of_nonneg (s := lo) (fun i hi' => sum_nonneg (hnon i hi'))).1 hz
  intro i his j hjs hid hdj
  have hi' : i ∈ lo := mem_filter.2 ⟨his, not_le.2 hid⟩
  have hj' : j ∈ hi := mem_filter.2 ⟨hjs, hdj⟩
  exact (sub_eq_zero.1 (((sum_eq_zero_iff_of_nonneg (hnon i hi')).1 (hzero i hi')) j hj')).symm

def batchFactor (B : ℕ) (s : ℝ) : ℝ := ∑ j ∈ range B, (1 - s) ^ j

def activeProbability (B : ℕ) (s : ℝ) : ℝ := 1 - (1 - s) ^ B

theorem activeProbability_factor (B : ℕ) (s : ℝ) :
    activeProbability B s = s * batchFactor B s := by
  simpa [activeProbability, batchFactor, mul_comm] using (geom_sum_mul_neg (1 - s) B).symm

theorem batchFactor_antitone (B : ℕ) {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 1) :
    batchFactor B y ≤ batchFactor B x :=
  sum_le_sum fun _ _ => pow_le_pow_left₀ (sub_nonneg.2 hy) (by linarith) _

theorem common_law_tail (s : Finset ℕ) (S : ℕ → ℝ) (B d : ℕ)
    (h0 : ∀ i ∈ s, 0 ≤ S i) (h1 : ∀ i ∈ s, S i ≤ 1) (hs : AntitoneOn S (s : Set ℕ))
    (hr : 0 < ∑ i ∈ s, S i) (he : 0 < ∑ i ∈ s, activeProbability B (S i)) :
    tailWeight s S d ≤ tailWeight s (fun i => activeProbability B (S i)) d := by
  apply normalized_tail_ge s _ _ d hr he
  intro i hi j hj hid hdj
  rw [activeProbability_factor, activeProbability_factor]
  have hc := batchFactor_antitone B (hs hi hj (le_trans hid.le hdj)) (h1 i hi)
  have hh := mul_le_mul_of_nonneg_left hc (mul_nonneg (h0 i hi) (h0 j hj))
  linarith only [hh]

theorem common_law_weight_ratio {B : ℕ} {s D E : ℝ} (hs : s ≠ 0) (hD : D ≠ 0) :
    (activeProbability B s / E) / (s / D) = D / E * batchFactor B s := by
  rw [activeProbability_factor]
  field_simp

theorem full_survival (B : ℕ) (hB : 0 < B) : activeProbability B 1 = 1 := by
  simp [activeProbability, ne_of_gt hB]

theorem no_survival (B : ℕ) : activeProbability B 0 = 0 := by simp [activeProbability]

/-- Includes zero-mass depth strata via the zero extension of conditional means. -/
theorem cycle_integral_weights {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (s : Finset ℕ) (A : ℕ → Set Ω) (φ : ℕ → Ω → ℝ)
    (hm : ∀ t ∈ s, MeasurableSet (A t))
    (hi : ∀ t ∈ s, IntegrableOn (φ t) (A t) μ) :
    (∫ ω, ∑ t ∈ s, (A t).indicator (φ t) ω ∂μ) =
      ∑ t ∈ s, μ.real (A t) * ((∫ ω in A t, φ t ω ∂μ) / μ.real (A t)) := by
  rw [integral_finsetSum s (fun t ht => (integrable_indicator_iff (hm t ht)).2 (hi t ht))]
  refine sum_congr rfl fun t ht => ?_
  rw [integral_indicator (hm t ht)]
  by_cases h : μ.real (A t) = 0
  · have hz : μ (A t) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h
    simp [Measure.restrict_eq_zero.2 hz, h]
  · field_simp

theorem uniform_depth_weights (B H : ℕ) (hB : 0 < B) :
    (∀ _t : Fin H, (1 : ℝ) / (∑ _i : Fin H, (1 : ℝ)) = 1 / H) ∧
    (∀ _t : Fin H, activeProbability B 1 / (∑ _i : Fin H, activeProbability B 1) = 1 / H) := by
  simp [full_survival B hB]


end CoRe.Occupation

