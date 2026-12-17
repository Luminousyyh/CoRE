import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

set_option maxHeartbeats 800000
noncomputable section
open Set MeasureTheory
open scoped Topology
namespace CoRe.Taylor
variable {E N F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Integral Taylor remainder along the actual line segment. The hypotheses are
first and second derivatives, not a remainder estimate. -/
theorem line_remainder (f : E → F) (D : E → E →L[ℝ] F)
    (H : E → E →L[ℝ] E →L[ℝ] F) (x h : E) (M : ℝ)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, HasFDerivAt f (D (x+t • h)) (x+t • h))
    (hh : ∀ t ∈ Icc (0:ℝ) 1, HasFDerivAt D (H (x+t • h)) (x+t • h))
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ‖H (x+t • h) h h‖ ≤ M) :
    ‖f (x+h)-f x-D x h‖ ≤ M/2 := by
  let g (t : ℝ) := D (x+t • h) h
  have path (t : ℝ) : HasDerivAt (fun t : ℝ => x+t • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  have gd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt g (H (x+t • h) h h) t := by
    have v := ((hh t ht).comp_hasDerivAt t (path t)).clm_apply (hasDerivAt_const t h)
    simpa [g] using v
  have gb (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖g t-g 0‖ ≤ M*t := by
    simpa using norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu => (gd u hu).hasDerivWithinAt) (fun u hu => hb u ⟨hu.1,hu.2.le⟩) t ht
  have gc : ContinuousOn g (Icc (0:ℝ) 1) := fun t ht => (gd t ht).continuousAt.continuousWithinAt
  have ri : IntervalIntegrable (fun t => g t-g 0) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact gc.sub continuousOn_const
  have rd (t : ℝ) (ht : t ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt (fun t => f (x+t • h)-t • D x h) (g t-D x h) t := by
    exact ((hd t (by simpa using ht)).comp_hasDerivAt t (path t)).sub
      (by simpa using (hasDerivAt_id t).smul_const (D x h))
  have eqi := intervalIntegral.integral_eq_sub_of_hasDerivAt rd (by simpa [g] using ri)
  have bn := intervalIntegral.norm_integral_le_of_norm_le (f := fun t => g t-g 0)
    (g := fun t => M*t) (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
    (Filter.Eventually.of_forall fun t ht => gb t ⟨ht.1.le,ht.2⟩)
    ((continuous_const.mul continuous_id).intervalIntegrable 0 1)
  simp only [g,zero_smul,add_zero] at bn
  rw [eqi] at bn
  rw [intervalIntegral.integral_const_mul,integral_id] at bn
  norm_num at bn
  simpa [sub_sub,add_comm,div_eq_mul_inv] using bn

/-- The four second-partial operator bounds imply the joint directional bound;
the mixed contribution occurs twice before integration. -/
theorem mixed_curvature (H : E × N →L[ℝ] E × N →L[ℝ] F) (δ : E) (ξ : N) (C : ℝ)
    (hss : ∀ a b : E, ‖H (a,0) (b,0)‖ ≤ C*‖a‖*‖b‖)
    (hsn : ∀ (a : E) (b : N), ‖H (a,0) (0,b)‖ ≤ C*‖a‖*‖b‖)
    (hns : ∀ (a : N) (b : E), ‖H (0,a) (b,0)‖ ≤ C*‖a‖*‖b‖)
    (hnn : ∀ a b : N, ‖H (0,a) (0,b)‖ ≤ C*‖a‖*‖b‖) :
    ‖H (δ,ξ) (δ,ξ)‖ ≤ C*(‖δ‖^2+2*‖δ‖*‖ξ‖+‖ξ‖^2) := by
  have he : (δ,ξ) = (δ,0)+(0,ξ) := by simp
  have hx : H (δ,ξ) (δ,ξ) =
      (H (δ,0) (δ,0) + H (δ,0) (0,ξ)) + (H (0,ξ) (δ,0) + H (0,ξ) (0,ξ)) := by
    conv_lhs => rw [he,map_add]; simp only [ContinuousLinearMap.add_apply,map_add]
    abel
  rw [hx]
  calc
    _ ≤ (‖H (δ,0) (δ,0)‖+‖H (δ,0) (0,ξ)‖) +
        (‖H (0,ξ) (δ,0)‖+‖H (0,ξ) (0,ξ)‖) :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ (C*‖δ‖*‖δ‖+C*‖δ‖*‖ξ‖)+(C*‖ξ‖*‖δ‖+C*‖ξ‖*‖ξ‖) :=
      add_le_add (add_le_add (hss δ δ) (hsn δ ξ)) (add_le_add (hns ξ δ) (hnn ξ ξ))
    _ = _ := by ring

/-- Exact paper remainder on a local domain. No bound is asserted when the
segment leaves U. U may be the product of state and noise neighbourhoods. -/
theorem local_mixed_remainder (f : E × N → F) (D : E × N → E × N →L[ℝ] F)
    (H : E × N → E × N →L[ℝ] E × N →L[ℝ] F)
    (U : Set (E × N)) (x δ : E) (ξ : N) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ p ∈ U, HasFDerivAt f (D p) p)
    (hh : ∀ p ∈ U, HasFDerivAt D (H p) p)
    (seg : ∀ t ∈ Icc (0:ℝ) 1, (x,0)+t • (δ,ξ) ∈ U)
    (hss : ∀ p ∈ U, ∀ a b : E, ‖H p (a,0) (b,0)‖ ≤ C*‖a‖*‖b‖)
    (hsn : ∀ p ∈ U, ∀ (a : E) (b : N), ‖H p (a,0) (0,b)‖ ≤ C*‖a‖*‖b‖)
    (hns : ∀ p ∈ U, ∀ (a : N) (b : E), ‖H p (0,a) (b,0)‖ ≤ C*‖a‖*‖b‖)
    (hnn : ∀ p ∈ U, ∀ a b : N, ‖H p (0,a) (0,b)‖ ≤ C*‖a‖*‖b‖) :
    ‖f (x+δ,ξ)-f (x,0)-(D (x,0) (δ,0)+D (x,0) (0,ξ))‖ ≤
      C*(‖δ‖^2+‖δ‖*‖ξ‖+‖ξ‖^2) := by
  have b := line_remainder f D H (x,0) (δ,ξ)
    (C*(‖δ‖^2+2*‖δ‖*‖ξ‖+‖ξ‖^2))
    (fun t ht => hd _ (seg t ht)) (fun t ht => hh _ (seg t ht))
    (fun t ht => mixed_curvature _ δ ξ C (hss _ (seg t ht)) (hsn _ (seg t ht))
      (hns _ (seg t ht)) (hnn _ (seg t ht)))
  have de : D (x,0) (δ,ξ) = D (x,0) (δ,0)+D (x,0) (0,ξ) := by
    rw [← map_add]; congr 1; simp
  simp only [Prod.mk_add_mk,zero_add,de] at b
  apply b.trans
  nlinarith [mul_nonneg hC (sq_nonneg ‖δ‖),mul_nonneg hC (sq_nonneg ‖ξ‖)]

/-- The three local terms scale exactly as stated for ξ = σ η. -/
theorem noise_scaling (δ : E) (η : N) {σ : ℝ} (hσ : 0 ≤ σ) :
    ‖δ‖^2+‖δ‖*‖σ • η‖+‖σ • η‖^2 =
      ‖δ‖^2+σ*‖δ‖*‖η‖+σ^2*‖η‖^2 := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hσ]
  ring

end CoRe.Taylor
