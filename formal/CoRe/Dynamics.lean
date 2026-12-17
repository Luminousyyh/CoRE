import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic

/-! Frozen stochastic chains on compact metric state spaces. -/

noncomputable section

open MeasureTheory Set Filter Function
open scoped Topology ENNReal BigOperators BoundedContinuousFunction

namespace CoRe.Dynamics

/-- Row-wise RMS normalization; all noise and learned noise matrices enter through `v`. -/
def rms {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (d ε : ℝ) (v : V) : V :=
  (Real.sqrt (‖v‖ ^ 2 / d + ε))⁻¹ • v

theorem rms_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) (v : V) : ‖rms d ε v‖ ≤ Real.sqrt d := by
  have he : 0 < ‖v‖ ^ 2 / d + ε := by positivity
  have hs := Real.sqrt_pos.2 he
  rw [rms, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs), ← div_eq_inv_mul,
    div_le_iff₀ hs]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, Real.sq_sqrt hd.le, Real.sq_sqrt he.le]
  field_simp
  nlinarith

theorem continuous_rms {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε) : Continuous (rms (V := V) d ε) := by
  unfold rms
  exact ((Real.continuous_sqrt.comp (((continuous_norm.pow 2).div_const d).add continuous_const)).inv₀
    (fun v => (Real.sqrt_pos.2 (show 0 < ‖v‖ ^ 2 / d + ε by positivity)).ne')).smul continuous_id

/-- One latent tensor is a finite family of normalized rows. The compact product uses
the sup norm; the continuous blocks can use any equivalent norm. -/
theorem compact_trap {I V Y : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] [TopologicalSpace Y] {d ε : ℝ} (hd : 0 < d) (hε : 0 < ε)
    {post : (I → V) → Y} (hpost : Continuous post) :
    ∃ K : Set Y, IsCompact K ∧ ∀ raw : I → V, post (fun i => rms d ε (raw i)) ∈ K := by
  let C : Set (I → V) := Set.pi univ (fun _ => Metric.closedBall (0 : V) (Real.sqrt d))
  refine ⟨post '' C, (isCompact_univ_pi (fun _ => isCompact_closedBall _ _)).image hpost, ?_⟩
  intro raw
  refine ⟨_, ?_, rfl⟩
  intro i _
  simpa [Metric.mem_closedBall, dist_zero_right] using rms_norm_le hd hε (raw i)

/-- The last cycle's deterministic low/high updates. -/
def lowUpdates {E : Type*} [Add E] (f : E → E) (e : E) (n : ℕ) (h l : E) : E :=
  (fun v => f (v + h + e))^[n] l

theorem continuous_lowUpdates {E : Type*} [TopologicalSpace E] [Add E] [ContinuousAdd E]
    {f : E → E} (hf : Continuous f) (e : E) (n : ℕ) :
    Continuous (fun p : E × E => lowUpdates f e n p.1 p.2) := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    simpa [lowUpdates, Function.iterate_succ_apply', Function.comp_def, Pi.add_apply] using
      hf.comp ((ih.add continuous_fst).add continuous_const)

theorem continuous_cyclePost {E : Type*} [TopologicalSpace E] [Add E] [ContinuousAdd E]
    {f : E → E} (hf : Continuous f) (e : E) (n : ℕ) :
    Continuous (fun p : E × E =>
      (f (p.1 + lowUpdates f e n p.1 p.2), lowUpdates f e n p.1 p.2)) :=
  (hf.comp (continuous_fst.add (continuous_lowUpdates hf e n))).prodMk
    (continuous_lowUpdates hf e n)

def correct (b : Bool) : ℤ := if b then 1 else 0
def up (a b : Bool) : ℤ := correct (!a && b)
def down (a b : Bool) : ℤ := correct (a && !b)

theorem flux_identity (c : ℕ → Bool) (n : ℕ) :
    correct (c n) - correct (c 0) =
      ∑ t ∈ Finset.range n, (up (c t) (c (t+1)) - down (c t) (c (t+1))) := by
  rw [← Finset.sum_range_sub (fun i => correct (c i))]
  refine Finset.sum_congr rfl fun t _ => ?_
  cases c t <;> cases c (t+1) <;> decide

theorem ever_gap (c : ℕ → Bool) (n : ℕ) :
    let ever := decide (∃ t ≤ n, c t = true)
    0 ≤ correct ever - correct (c n) ∧ correct ever - correct (c n) ≤
      ∑ t ∈ Finset.range n, down (c t) (c (t+1)) := by
  classical
  dsimp only
  induction n with
  | zero =>
    cases h : c 0 <;> simp [h, correct]
  | succ n ih =>
    have he : (∃ t ≤ n+1, c t = true) ↔ (∃ t ≤ n, c t = true) ∨ c (n+1) = true := by
      constructor
      · rintro ⟨t, ht, hc⟩
        rcases Nat.le_or_eq_of_le_succ ht with h | h
        · exact Or.inl ⟨t,h,hc⟩
        · exact Or.inr (by simpa [h] using hc)
      · rintro (⟨t, ht, hc⟩|hc)
        · exact ⟨t, by omega, hc⟩
        · exact ⟨_, le_rfl, hc⟩
    rw [Finset.sum_range_succ]
    by_cases e : ∃ t ≤ n, c t = true <;> cases h : c n <;> cases k : c (n+1)
    all_goals simp [he, e, h, k, down, correct] at *
    all_goals omega

section Kernel

variable {X Z : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Z]

/-- One-step law with fresh independent noise, for a jointly measurable transition. -/
def step (noise : ProbabilityMeasure Z) {F : X × Z → X} (hF : Measurable F)
    (μ : ProbabilityMeasure X) : ProbabilityMeasure X :=
  (μ.prod noise).map hF.aemeasurable

theorem feller (noise : ProbabilityMeasure Z) {F : X × Z → X} (hF : Measurable F)
    (hc : ∀ z, Continuous (fun x => F (x,z))) (f : X →ᵇ ℝ) :
    Continuous fun x => ∫ z, f (F (x,z)) ∂noise := by
  apply continuous_of_dominated (bound := fun _ => ‖f‖)
  · intro x
    exact (f.continuous.measurable.comp (hF.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  · exact fun x => ae_of_all _ (fun z => f.norm_coe_le_norm _)
  · exact integrable_const _
  · exact ae_of_all _ fun z => f.continuous.comp (hc z)

theorem expectation_step (noise : ProbabilityMeasure Z) {F : X × Z → X} (hF : Measurable F)
    (μ : ProbabilityMeasure X) (f : X →ᵇ ℝ) :
    ∫ x, f x ∂(step noise hF μ : Measure X) = ∫ x, ∫ z, f (F (x,z)) ∂noise ∂μ := by
  rw [step, ProbabilityMeasure.toMeasure_map, integral_map hF.aemeasurable
    f.continuous.aestronglyMeasurable, ProbabilityMeasure.toMeasure_prod]
  apply integral_prod
  exact Integrable.of_bound ((f.continuous.measurable.comp hF).aestronglyMeasurable) ‖f‖
    (ae_of_all _ fun _ => f.norm_coe_le_norm _)

/-- The first `n+1` laws of a trajectory averaged in measure space. -/
def cesaro (q : ℕ → ProbabilityMeasure X) (n : ℕ) : ProbabilityMeasure X :=
  ⟨((n+1 : ℝ≥0∞)⁻¹) • ∑ j ∈ Finset.range (n+1), (q j : Measure X), by
    constructor
    simp [Measure.smul_apply, Measure.finsetSum_apply, ENNReal.inv_mul_cancel]⟩

theorem integral_cesaro (q : ℕ → ProbabilityMeasure X) (n : ℕ) (f : X →ᵇ ℝ) :
    ∫ x, f x ∂(cesaro q n : Measure X) =
      (∑ j ∈ Finset.range (n+1), ∫ x, f x ∂(q j : Measure X)) / (n+1) := by
  rw [cesaro, ProbabilityMeasure.coe_mk, integral_smul_measure,
    integral_finsetSum_measure (fun j _ => f.integrable _)]
  simp [ENNReal.toReal_add, smul_eq_mul, div_eq_inv_mul]

/-- Krylov–Bogoliubov on the compact trapping state space, by a weakly convergent
subsequence of the Cesàro laws. -/
theorem exists_invariant [CompactSpace X] (noise : ProbabilityMeasure Z)
    {F : X × Z → X} (hF : Measurable F) (hc : ∀ z, Continuous (fun x => F (x,z)))
    (μ₀ : ProbabilityMeasure X) : ∃ π : ProbabilityMeasure X, step noise hF π = π := by
  let P := step noise hF
  let q (n : ℕ) := P^[n] μ₀
  obtain ⟨π, k, hk, hπ⟩ := CompactSpace.tendsto_subseq (cesaro q)
  refine ⟨π, ProbabilityMeasure.toMeasure_injective ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let Pf : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨_, feller noise hF hc f⟩
  let H := fun (ν : ProbabilityMeasure X) (u : X →ᵇ ℝ) => ∫ x, u x ∂(ν : Measure X)
  have hPf (ν : ProbabilityMeasure X) : H (P ν) f = H ν Pf := expectation_step noise hF ν f
  have hweak := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hπ
  have hdiff := (hweak Pf).sub (hweak f)
  have hid (n : ℕ) : H (cesaro q n) Pf - H (cesaro q n) f =
      (H (q (n+1)) f - H (q 0) f) / (n+1) := by
    change (∫ x, Pf x ∂(cesaro q n : Measure X)) - (∫ x, f x ∂(cesaro q n : Measure X)) = _
    rw [integral_cesaro, integral_cesaro, ← sub_div, ← Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_range_sub (fun i => H (q i) f)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change H (q i) Pf - H (q i) f = _
    rw [← hPf]
    simp only [q, Function.iterate_succ_apply']
  have hzero : Tendsto (fun n => H (cesaro q n) Pf - H (cesaro q n) f) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by
      exact (by simpa [Function.comp_def, Nat.cast_add] using (tendsto_const_div_atTop_nhds_zero_nat (2 * ‖f‖)).comp (tendsto_add_atTop_nat 1) : Tendsto (fun n : ℕ => (2*‖f‖) / ((n:ℝ)+1)) atTop (𝓝 0)))
    filter_upwards with n
    rw [hid, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (by
      linarith [f.norm_integral_le_norm (q (n+1) : Measure X), f.norm_integral_le_norm (q 0 : Measure X)])) (by positivity)
  have hz : H π Pf - H π f = 0 := tendsto_nhds_unique hdiff (hzero.comp hk.tendsto_atTop)
  exact (hPf π).trans (sub_eq_zero.mp hz)

end Kernel

end CoRe.Dynamics
