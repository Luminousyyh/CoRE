import CoRe.Joint
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped Topology
namespace CoRe.LocalDomain
variable {E N F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The usual open-domain C² premise supplies both derivative fields used in
Taylor.local_mixed_remainder. The four second-partial bounds are separate. -/
theorem derivatives_of_C2 (f : E × N → F) {U : Set (E × N)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ 2 f U) :
    (∀ p ∈ U, HasFDerivAt f (fderiv ℝ f p) p) ∧
    (∀ p ∈ U, HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) p) p) := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  exact ⟨fun p hp => ((hf.differentiableOn (by norm_num) p hp).differentiableAt (hU.mem_nhds hp)).hasFDerivAt,
    fun p hp => ((h1.differentiableOn (by norm_num) p hp).differentiableAt (hU.mem_nhds hp)).hasFDerivAt⟩

/-- Unit-amplitude Gaussian noise has a finite fourth moment and strictly
positive probability above every finite bound. -/
theorem gaussian_unbounded_fourth :
    MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 1) ∧
    ∀ b : ℝ, 0 < gaussianReal 0 1 (Ioi b) := by
  refine ⟨memLp_id_gaussianReal' 4 (by norm_num),?_⟩
  intro b
  apply pos_iff_ne_zero.mpr
  intro h
  have hz := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero h
  simp at hz

/-- Sufficient invariant-ball estimate in the model with a bounded innovation.
R is the actual one-step remainder on the regularity domain. -/
theorem bounded_step (A : E →L[ℝ] E) (B : N →L[ℝ] E) (δ : E) (ξ : N) (R : E)
    {r b C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hd : ‖δ‖ ≤ r) (hz : ‖ξ‖ ≤ b)
    (hR : ‖R‖ ≤ C*(‖δ‖^2 + ‖δ‖*‖ξ‖ + ‖ξ‖^2))
    (certificate : ‖A‖ + ‖B‖*b/r + C*(r+b+b^2/r) ≤ 1) :
    ‖A δ + B ξ + R‖ ≤ r := by
  have b0 := (norm_nonneg ξ).trans hz
  have rem : ‖R‖ ≤ C*(r^2+r*b+b^2) := by
    apply hR.trans
    exact mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (pow_le_pow_left₀ (norm_nonneg δ) hd 2)
        (mul_le_mul hd hz (norm_nonneg ξ) hr.le)) (pow_le_pow_left₀ (norm_nonneg ξ) hz 2)) hC
  have c := mul_le_mul_of_nonneg_right certificate hr.le
  field_simp [hr.ne'] at c
  calc
    _ ≤ (‖A δ‖+‖B ξ‖)+‖R‖ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖A‖*r+‖B‖*b+C*(r^2+r*b+b^2) := add_le_add (add_le_add
      ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _)))
      ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))) rem
    _ ≤ r := by nlinarith

/-- Exact appendix arithmetic using the stated bound on the remainder. -/
theorem coarse_ball_counterexample :
    (1/5:ℝ)+(1/2)*(1/2)+(1/20)*(1+1/2+(1/2)^2) = 43/80 ∧
    3*(1/100:ℝ)*1 < 1 ∧ (1/100:ℝ)*20^2 = 4 ∧ 1 < (1/100:ℝ)*20^2 := by norm_num

/-- Even when C is literally a Hessian bound, a smooth scalar example with
zero drift and zero linear noise gain leaves the radius-one ball. -/
theorem coarse_ball_smooth :
    let f := fun ξ : ℝ => (1/200:ℝ)*ξ^2
    f 0 = 0 ∧ deriv f 0 = 0 ∧ (∀ ξ, deriv (deriv f) ξ = 1/100) ∧
      3*(1/100:ℝ)*1 < 1 ∧ f 20 = 2 ∧ 1 < f 20 := by
  dsimp only
  have d : deriv (fun ξ : ℝ => (1/200:ℝ)*ξ^2) = fun ξ => (1/100:ℝ)*ξ := by
    funext ξ
    rw [deriv_const_mul_field,deriv_pow_field]
    norm_num
    ring
  rw [d]
  norm_num [deriv_const_mul_field]

end CoRe.LocalDomain
