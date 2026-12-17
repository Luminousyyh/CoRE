import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-! Local margin certificates and the second moment used in their probability bound. -/

noncomputable section
open scoped NNReal
open MeasureTheory Metric ProbabilityTheory Set

namespace CoRe.Margin

variable {E : Type*} [PseudoMetricSpace E] {m : E → ℝ} {s x : E}
variable {L : ℝ≥0} {γ : ℝ} {U : Set E}

theorem lower_on_closedBall (hL : 0 < (L : ℝ)) (hγ : 0 < γ) (hm : γ ≤ m s)
    (hU : closedBall s (γ / L) ⊆ U) (hlip : LipschitzOnWith L m U)
    (hx : dist x s ≤ γ / L) : γ - L * dist x s ≤ m x := by
  have hs := hU (mem_closedBall_self (div_nonneg hγ.le hL.le))
  have h := hlip.dist_le_mul x (hU (mem_closedBall.mpr hx)) s hs
  rw [Real.dist_eq] at h
  linarith [(abs_le.mp h).1]

theorem positive_on_ball (hL : 0 < (L : ℝ)) (hγ : 0 < γ) (hm : γ ≤ m s)
    (hU : closedBall s (γ / L) ⊆ U) (hlip : LipschitzOnWith L m U)
    (hx : dist x s < γ / L) : 0 < m x := by
  have := lower_on_closedBall hL hγ hm hU hlip hx.le
  have := (lt_div_iff₀ hL).mp hx
  linarith [mul_comm (dist x s) (L : ℝ)]

theorem sharp_model_lipschitz (s : E) (γ : ℝ) (L : ℝ≥0) :
    LipschitzWith L (fun x : E => γ - L * dist x s) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, show γ - L * dist x s - (γ - L * dist y s) =
    L * (dist y s - dist x s) by ring, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ L from L.2)]
  exact mul_le_mul_of_nonneg_left
    ((abs_sub_le_iff).2 ⟨by linarith [dist_triangle y x s, dist_comm y x],
                          by linarith [dist_triangle x y s]⟩) L.2

theorem sharp_boundary (hL : 0 < (L : ℝ)) (hx : dist x s = γ / L) :
    γ - L * dist x s = 0 := by rw [hx]; field_simp; ring

theorem sharp_exterior (hL : 0 < (L : ℝ)) (hx : γ / L < dist x s) :
    γ - L * dist x s < 0 := by
  have := (div_lt_iff₀ hL).mp hx
  linarith [mul_comm (dist x s) (L : ℝ)]

theorem failure_probability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → E) (hL : 0 < (L : ℝ)) (hγ : 0 < γ)
    (hm : γ ≤ m s) (hU : closedBall s (γ / L) ⊆ U) (hlip : LipschitzOnWith L m U)
    {M : ℝ} (hint : Integrable (fun ω => dist (X ω) s ^ 2) μ)
    (hmoment : (∫ ω, dist (X ω) s ^ 2 ∂μ) ≤ M) :
    μ.real {ω | m (X ω) ≤ 0} ≤ μ.real {ω | γ / L ≤ dist (X ω) s} ∧
    μ.real {ω | γ / L ≤ dist (X ω) s} ≤ (L : ℝ)^2 * M / γ^2 := by
  refine ⟨measureReal_mono ?_, ?_⟩
  · intro ω hω
    exact le_of_not_gt (fun hx => (not_lt_of_ge hω) (positive_on_ball hL hγ hm hU hlip hx))
  · have heq : {ω | (γ / (L : ℝ)) ^ 2 ≤ dist (X ω) s ^ 2} =
        {ω | γ / L ≤ dist (X ω) s} := by
      ext ω
      exact sq_le_sq₀ (div_nonneg hγ.le hL.le) dist_nonneg
    have mark := (mul_meas_ge_le_integral_of_nonneg (ae_of_all μ (fun ω => sq_nonneg (dist (X ω) s)))
      hint ((γ / (L : ℝ))^2)).trans hmoment
    rw [heq, div_pow] at mark
    apply (le_div_iff₀ (sq_pos_of_pos hγ)).mpr
    have h' := (div_le_iff₀ (sq_pos_of_pos hL)).mp
      (show γ ^ 2 * μ.real {ω | γ / L ≤ dist (X ω) s} / (L : ℝ) ^ 2 ≤ M by
        rwa [div_mul_eq_mul_div] at mark)
    linarith [mul_comm M ((L : ℝ)^2), mul_comm (γ^2) (μ.real {ω | γ / L ≤ dist (X ω) s})]

/-- Trace plus squared coordinate mean. The trace alone applies to centered perturbations. -/
theorem second_moment_eq_trace_add_mean {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → EuclideanSpace ℝ ι)
    (hX : ∀ i, MemLp (fun ω => X ω i) 2 μ) :
    (∫ ω, ‖X ω‖ ^ 2 ∂μ) =
      (∑ i, variance (fun ω => X ω i) μ) + ∑ i, (∫ ω, X ω i ∂μ)^2 := by
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  rw [integral_finsetSum _ (fun i _ => (hX i).integrable_sq), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [variance_eq_sub (hX i)]
  simp

end CoRe.Margin

#print axioms CoRe.Margin.lower_on_closedBall
#print axioms CoRe.Margin.positive_on_ball
#print axioms CoRe.Margin.sharp_model_lipschitz
#print axioms CoRe.Margin.sharp_boundary
#print axioms CoRe.Margin.sharp_exterior
#print axioms CoRe.Margin.failure_probability
#print axioms CoRe.Margin.second_moment_eq_trace_add_mean
