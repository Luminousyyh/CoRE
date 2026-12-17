import CoRe.Coverage
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

namespace CoRe.Exchange

open MeasureTheory Set Filter ProbabilityTheory Asymptotics
open scoped Topology ENNReal

noncomputable section

variable {X Ω A : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace A]
variable (μ : Measure X) [IsProbabilityMeasure μ]

def laplace (rate : X → ℝ) (s : ℝ) := ∫ x, Real.exp (-s * rate x) ∂μ

theorem effective_chains {K : ℕ} (κ : Kernel X Ω) [IsMarkovKernel κ] (paths : Fin K → Ω → A)
    (hm : ∀ i, Measurable (paths i)) (hi : ∀ᵐ x ∂μ, iIndepFun paths (κ x))
    (F : Set A) (hF : MeasurableSet F) (rate : X → ℝ) (g : ℝ)
    (hh : ∀ᵐ x ∂μ, ∀ i, (κ x).real (paths i ⁻¹' Fᶜ) = Real.exp (-g * rate x)) :
    1 - (κ ∘ₘ μ).real (Coverage.covered paths F) = laplace μ rate (K*g) := by
  rw [Coverage.mixture_event μ κ _ (Coverage.measurable_covered paths hm hF)]
  change 1 - _ = ∫ x, _ ∂μ
  have hone : (∫ _ : X, (1:ℝ) ∂μ)=1 := by simp
  conv_lhs => lhs; rw [←hone]
  rw [←integral_sub (integrable_const _) (Coverage.integrable_kernel_prob _ _ (Coverage.measurable_covered paths hm hF))]
  apply integral_congr_ae
  filter_upwards [hi,hh] with x hx h
  rw [Coverage.failure_product (κ x) paths hm hx F hF]
  simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin, ←Real.exp_nat_mul]
  congr 1; ring

def moment (rate : X → ℝ) (n : ℕ) (s : ℝ) := ∫ x, (-rate x)^n * Real.exp (-s*rate x) ∂μ

/-- This bound needs no moments of the un-tilted rate distribution. -/
theorem tilted_bound {a s l : ℝ} (ha : 0<a) (hs : a≤s) (hl : 0≤l) (n : ℕ) :
    ‖(-l)^n * Real.exp (-s*l)‖ ≤ (n.factorial:ℝ)/a^n := by
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_neg,abs_of_nonneg hl,abs_of_pos (Real.exp_pos _)]
  have h := (div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).mp
    (Real.pow_div_factorial_le_exp (a*l) (mul_nonneg ha.le hl) n)
  have h' : l^n * Real.exp (-a*l) ≤ (n.factorial:ℝ)/a^n := by
    rw [le_div_iff₀ (pow_pos ha n)]
    rw [neg_mul,Real.exp_neg]
    rw [mul_pow] at h
    apply (le_of_mul_le_mul_right (a := Real.exp (a*l)) ?_ (Real.exp_pos _))
    field_simp
    linarith
  refine le_trans ?_ h'
  gcongr


theorem integrable_moment {rate : X → ℝ} (hm : Measurable rate) (hl : ∀ x, 0≤rate x) {s : ℝ} (hs : 0<s) (n : ℕ) :
    Integrable (fun x => (-rate x)^n * Real.exp (-s*rate x)) μ := by
  apply Integrable.of_bound (by fun_prop) ((n.factorial:ℝ)/s^n)
  exact ae_of_all _ fun x => tilted_bound hs le_rfl (hl x) n

theorem derivative_moment {rate : X → ℝ} (hm : Measurable rate) (hl : ∀ x, 0≤rate x)
    {s : ℝ} (hs : 0<s) (n : ℕ) : HasDerivAt (moment μ rate n) (moment μ rate (n+1) s) s := by
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t x => (-rate x)^n * Real.exp (-t*rate x))
    (F' := fun t x => (-rate x)^(n+1) * Real.exp (-t*rate x)) (s := Ioi (s/2))
    (bound := fun _ => ((n+1).factorial:ℝ)/(s/2)^(n+1)) (Ioi_mem_nhds (by linarith))
    (Eventually.of_forall fun t => by fun_prop) (integrable_moment μ hm hl hs n) (by fun_prop)
    (ae_of_all μ fun x t ht => tilted_bound (by linarith) ht.le (hl x) (n+1))
    (integrable_const _) ?_).2
  filter_upwards with x
  intro t _
  have h := (((hasDerivAt_id t).neg.mul_const (rate x)).exp).const_mul ((-rate x)^n)
  convert h using 1 <;> first | rfl | (simp only [pow_succ, Pi.neg_apply, id_eq]; ring)

theorem completely_monotone {rate : X → ℝ} (hm : Measurable rate) (hl : ∀ x, 0≤rate x)
    (n : ℕ) {s : ℝ} (hs : 0<s) : 0 ≤ (-1:ℝ)^n * iteratedDeriv n (laplace μ rate) s := by
  have hi (k : ℕ) : ∀ t : ℝ, 0<t → iteratedDeriv k (laplace μ rate) t = moment μ rate k t := by
    induction k with
    | zero => intro t _; simp [moment,laplace]
    | succ k ih =>
      intro t ht
      rw [iteratedDeriv_succ]
      have he : iteratedDeriv k (laplace μ rate) =ᶠ[𝓝 t] moment μ rate k :=
        Filter.mem_of_superset (Ioi_mem_nhds ht) (fun u hu => ih u hu)
      exact he.deriv_eq.trans (derivative_moment μ hm hl ht k).deriv
  rw [hi n s hs,moment,←integral_const_mul]
  apply integral_nonneg
  intro x
  change 0 ≤ (-1:ℝ)^n * ((-rate x)^n * Real.exp (-s*rate x))
  rw [neg_eq_neg_one_mul (rate x),mul_pow]
  nlinarith [mul_nonneg (sq_nonneg ((-1:ℝ)^n)) (mul_nonneg (pow_nonneg (hl x) n) (Real.exp_pos (-s*rate x)).le)]

theorem continuous_at_zero {rate : X → ℝ} (hm : Measurable rate) (hl : ∀ x, 0≤rate x) :
    ContinuousWithinAt (laplace μ rate) (Ici 0) 0 := by
  change Tendsto _ _ _
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · exact Eventually.of_forall fun _ => by fun_prop
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (hl x))
  · exact integrable_const _
  · exact ae_of_all _ fun x => (by fun_prop : Continuous (fun t : ℝ => Real.exp (-t*rate x))).continuousAt.continuousWithinAt

theorem allocation_concave {g : ℝ → ℝ} {T : ℝ} (hT : 0≤T) (hg : ConcaveOn ℝ (Icc 0 T) g) (hz : g 0=0)
    {x y : ℝ} (hx : 0<x) (hxy : x≤y) (hy : y≤T) : g y/y ≤ g x/x := by
  have h := hg.neg.secant_mono (left_mem_Icc.mpr hT) (show x∈Icc 0 T from ⟨hx.le,hxy.trans hy⟩)
    (show y∈Icc 0 T from ⟨hx.le.trans hxy,hy⟩) hx.ne' (hx.trans_le hxy).ne' hxy
  simpa [hz, neg_div] using (neg_le_neg h)

theorem allocation_convex {g : ℝ → ℝ} {T : ℝ} (hT : 0≤T) (hg : ConvexOn ℝ (Icc 0 T) g) (hz : g 0=0)
    {x y : ℝ} (hx : 0<x) (hxy : x≤y) (hy : y≤T) : g x/x ≤ g y/y := by
  simpa [hz] using hg.secant_mono (left_mem_Icc.mpr hT) (show x∈Icc 0 T from ⟨hx.le,hxy.trans hy⟩)
    (show y∈Icc 0 T from ⟨hx.le.trans hxy,hy⟩) hx.ne' (hx.trans_le hxy).ne' hxy

theorem interior_max {g : ℝ → ℝ} {t d : ℝ} (ht : 0<t) (hg : HasDerivAt g d t)
    (h : IsLocalMax (fun x => g x/x) t) : d = g t/t := by
  have he := h.deriv_eq_zero
  have hd := hg.div (hasDerivAt_id t) ht.ne'
  change deriv (g / id) t = 0 at he
  rw [hd.deriv] at he
  apply (eq_div_iff ht.ne').mpr
  have := (div_eq_zero_iff.mp he).resolve_right (pow_ne_zero 2 ht.ne')
  simpa using sub_eq_zero.mp this

theorem integer_budget (N T K : ℕ) (h : K*T ≤ N) (hT : 0<T) {g : ℝ} (hg : 0≤g) :
    (K:ℝ)*g ≤ (N/T:ℕ)*g ∧ N/T*T ≤ N := by
  exact ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_div_iff_mul_le hT).mpr h) hg,Nat.div_mul_le_self ..⟩

theorem laplace_integrable {rate : X → ℝ} (hm : Measurable rate) (hl : ∀ x, 0 ≤ rate x)
    {s : ℝ} (hs : 0 ≤ s) : Integrable (fun x => Real.exp (-s * rate x)) μ := by
  apply Integrable.of_bound (by fun_prop) 1
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (hl x)

theorem laplace_strictAnti {rate : X → ℝ} (hm : Measurable rate) (hl : ∀ x, 0 ≤ rate x)
    (hpos : 0 < μ {x | 0 < rate x}) : StrictAntiOn (laplace μ rate) (Ici 0) := by
  intro s hs t ht hst
  have hi := (laplace_integrable μ hm hl hs).sub (laplace_integrable μ hm hl ht)
  let D (x : X) := Real.exp (-s*rate x) - Real.exp (-t*rate x)
  have hd : ∀ x, 0 ≤ D x := fun x => sub_nonneg.mpr
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hst.le) (hl x)))
  have sub : {x | 0 < rate x} ⊆ Function.support D := fun x hx => ne_of_gt
    (sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (neg_lt_neg hst) hx)))
  have h := (integral_pos_iff_support_of_nonneg hd hi).mpr (hpos.trans_le (measure_mono sub))
  change 0 < ∫ x, Real.exp (-s*rate x) - Real.exp (-t*rate x) ∂μ at h
  rw [integral_sub (laplace_integrable μ hm hl hs) (laplace_integrable μ hm hl ht)] at h
  exact sub_pos.mp h

theorem zero_rates {rate : X → ℝ} (hz : ∀ᵐ x ∂μ, rate x = 0) (s : ℝ) :
    laplace μ rate s = 1 := by
  unfold laplace
  calc
    _ = ∫ _ : X, (1:ℝ) ∂μ := integral_congr_ae (hz.mono fun x h => by simp [h])
    _ = _ := by simp

theorem optimal_allocation_iff {rate : X → ℝ} (hm : Measurable rate) (hl : ∀ x, 0 ≤ rate x)
    (hpos : 0 < μ {x | 0 < rate x}) {N u v : ℝ} (hN : 0 < N) (hu : 0≤u) (hv : 0≤v) :
    laplace μ rate (N*u) ≤ laplace μ rate (N*v) ↔ v ≤ u := by
  have h := laplace_strictAnti μ hm hl hpos
  rw [h.le_iff_ge (mul_nonneg hN.le hu) (mul_nonneg hN.le hv), mul_le_mul_iff_right₀ hN]

theorem breadth_asymptotic {rate : X → ℝ} {C a g : ℝ} (hg : 0 < g)
    (h : (laplace μ rate) ~[atTop] (fun s : ℝ => C * s ^ (-a))) :
    (fun k : ℕ => laplace μ rate (k*g)) ~[atTop] (fun k : ℕ => C * ((k:ℝ)*g)^(-a)) :=
  h.comp_tendsto (tendsto_natCast_atTop_atTop.atTop_mul_const hg)

/-- Integrating the square of a centered exponential under an unnormalised
exponential tilt proves the adjacent discrete log-convexity inequality. -/
theorem adjacent_logconvex {rate : X → ℝ} (hm : Measurable rate) (hl : ∀ x, 0≤rate x)
    {s c : ℝ} (hs : 0≤s) (hc : 0≤c) :
    (laplace μ rate (s+c))^2 ≤ laplace μ rate s * laplace μ rate (s+c+c) := by
  let z := laplace μ rate (s+c) / laplace μ rate s
  let f (t : ℝ) (x : X) := Real.exp (-t*rate x)
  have hi (t : ℝ) (ht : 0≤t) : Integrable (f t) μ := laplace_integrable μ hm hl ht
  have hmean : 0 ≤ ∫ x, f (s+c+c) x - (2*z) * f (s+c) x + z^2 * f s x ∂μ := by
    apply integral_nonneg
    intro x
    have h (u v : ℝ) : f (u+v) x = f u x * f v x := by
      simp only [f, ←Real.exp_add]; congr 1; ring
    change 0 ≤ f (s+c+c) x - 2*z*f (s+c) x +z^2*f s x
    rw [h (s+c) c, h s c]
    nlinarith [mul_nonneg (Real.exp_pos (-s*rate x)).le (sq_nonneg (f c x-z)),
      show f s x = Real.exp (-s*rate x) from rfl]
  have i₁ : Integrable (fun x => f (s+c+c) x - (2*z)*f (s+c) x) μ :=
    (hi _ (by linarith)).sub ((hi _ (by linarith)).const_mul _)
  have i₂ := (hi s hs).const_mul (z^2)
  have i₃ := (hi (s+c) (add_nonneg hs hc)).const_mul (2*z)
  rw [integral_add i₁ i₂, integral_sub (hi (s+c+c) (by linarith)) i₃,
      integral_const_mul, integral_const_mul] at hmean
  have hpos : 0 < laplace μ rate s := integral_exp_pos (hi s hs)
  change 0 ≤ laplace μ rate (s+c+c) - (2*z)*laplace μ rate (s+c) + z^2*laplace μ rate s at hmean
  dsimp [z] at hmean
  have he : laplace μ rate (s+c) / laplace μ rate s * laplace μ rate s = laplace μ rate (s+c) :=
    div_mul_cancel₀ _ hpos.ne'
  have hmul := mul_nonneg hmean hpos.le
  nlinarith only [hmul, he, congrArg (fun v : ℝ => v^2) he,
    congrArg (fun v : ℝ => v * laplace μ rate (s+c)) he]

theorem pooled_hazard_decreases {rate : X → ℝ} (hm : Measurable rate) (hl : ∀ x, 0≤rate x)
    {s c : ℝ} (hs : 0≤s) (hc : 0≤c) :
    1 - laplace μ rate (s+c+c)/laplace μ rate (s+c) ≤
      1 - laplace μ rate (s+c)/laplace μ rate s := by
  have h₁ : 0 < laplace μ rate s := integral_exp_pos (laplace_integrable μ hm hl hs)
  have h₂ : 0 < laplace μ rate (s+c) := integral_exp_pos (laplace_integrable μ hm hl (add_nonneg hs hc))
  apply sub_le_sub_left
  apply (div_le_div_iff₀ h₁ h₂).mpr
  nlinarith [adjacent_logconvex μ hm hl hs hc]

theorem individual_hazard (l s c : ℝ) :
    1 - Real.exp (-(s+c)*l)/Real.exp (-s*l) = 1 - Real.exp (-c*l) := by
  rw [← Real.exp_sub]
  congr 2
  ring

/-- A pool may lose correctness after its first hit. The exact error uses
the same joint evaluation law for both covered events. -/
theorem final_failure_correction {K : ℕ} (κ : Kernel X Ω) [IsMarkovKernel κ]
    (paths : Fin K → Ω → Coverage.Path) (hm : ∀ i, Measurable (paths i))
    (hi : ∀ᵐ x ∂μ, iIndepFun paths (κ x)) (T : ℕ) (rate : X → ℝ) (g : ℝ)
    (hh : ∀ᵐ x ∂μ, ∀ i, (κ x).real (paths i ⁻¹' (Coverage.ever T)ᶜ) = Real.exp (-g * rate x)) :
    1 - (κ ∘ₘ μ).real (Coverage.covered paths (Coverage.rightAt T)) = laplace μ rate (K*g) +
      ((κ ∘ₘ μ).real (Coverage.covered paths (Coverage.ever T)) -
       (κ ∘ₘ μ).real (Coverage.covered paths (Coverage.rightAt T))) := by
  rw [←effective_chains μ κ paths hm hi _ (Coverage.ever_meas T) rate g hh]
  ring

/-- Absorption is imposed on sampled paths, rather than on the measurable
space of all possible paths. -/
theorem absorbing_failure {K : ℕ} (κ : Kernel X Ω) [IsMarkovKernel κ]
    (paths : Fin K → Ω → Coverage.Path) (hm : ∀ i, Measurable (paths i))
    (hi : ∀ᵐ x ∂μ, iIndepFun paths (κ x)) {T : ℕ} (hT : 1 ≤ T) (rate : X → ℝ) (g : ℝ)
    (hh : ∀ᵐ x ∂μ, ∀ i, (κ x).real (paths i ⁻¹' (Coverage.ever T)ᶜ) = Real.exp (-g * rate x))
    (ha : ∀ᵐ w ∂(κ ∘ₘ μ), ∀ i t, 1 ≤ t → t ≤ T → paths i w t = true → paths i w T = true) :
    1 - (κ ∘ₘ μ).real (Coverage.covered paths (Coverage.rightAt T)) = laplace μ rate (K*g) := by
  rw [←effective_chains μ κ paths hm hi _ (Coverage.ever_meas T) rate g hh]
  congr 1
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [ha] with w hw
  apply propext
  constructor
  · exact fun hit => Coverage.covered_mono paths (Coverage.rightAt_sub_ever hT) hit
  · intro hit
    obtain ⟨i, ht⟩ := mem_iUnion.mp hit
    obtain ⟨t, ht⟩ := mem_iUnion.mp ht
    obtain ⟨ht', hc⟩ := mem_iUnion.mp ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht'
    exact mem_iUnion.mpr ⟨i,hw i t ht1 ht2 hc⟩

/-- On any admissible nonnegative width, positive mass of positive rates identifies
the population width from the failure probability. -/
theorem unique_effective_width {rate : X → ℝ} (hm : Measurable rate)
    (hl : ∀ x, 0 ≤ rate x) (hpos : 0 < μ {x | 0 < rate x})
    {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    laplace μ rate κ = laplace μ rate s ↔ κ = s :=
  ⟨fun he => (laplace_strictAnti μ hm hl hpos).injOn hκ hs he, congrArg _⟩

theorem zero_rates_nonidentification {rate : X → ℝ} (hz : ∀ᵐ x ∂μ, rate x = 0) :
    laplace μ rate 1 = laplace μ rate 4 ∧ (1 : ℝ) ≠ 4 := by
  rw [zero_rates μ hz, zero_rates μ hz]
  norm_num

/-- The empirical frontier has no rounding loss whenever the depth divides the budget. -/
theorem divisible_budget_score {N T : ℕ} (hT : 0 < T) (hd : T ∣ N) (g : ℝ) :
    ((N / T : ℕ) : ℝ) * g = N * (g / T) := by
  have h : ((N/T : ℕ) : ℝ) * (T : ℝ) = (N : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hd
  field_simp [Nat.cast_ne_zero.mpr hT.ne']
  linarith [congrArg (fun x : ℝ => x*g) h]

def burnIn (t : ℝ) := max (t - 1) 0 / 15

theorem burnIn_ratio_strict : StrictMonoOn (fun t => burnIn t / t) (Ici 1) := by
  intro x hx y hy hxy
  have hx' : 1 ≤ x := hx
  have hy' : 1 ≤ y := hy
  simp only [burnIn, max_eq_left (sub_nonneg.mpr hx'), max_eq_left (sub_nonneg.mpr hy')]
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  linarith

theorem integer_burnIn_counterexample :
    burnIn 0 = 0 ∧ burnIn 16 = 1 ∧
    ((24/16 : ℕ) : ℝ) * burnIn 16 = 1 ∧
    ((24/8 : ℕ) : ℝ) * burnIn 8 = 7/5 ∧
    Real.exp (-((24/8 : ℕ) : ℝ) * burnIn 8) <
      Real.exp (-((24/16 : ℕ) : ℝ) * burnIn 16) := by
  norm_num [burnIn, Real.exp_lt_exp]

/-- Inverse interpolation in (-log failure, log width) coordinates, as used by
the finite-grid validation diagnostic. -/
def interpWidth (k₁ k₂ f₁ f₂ f : ℝ) :=
  Real.exp (Real.log k₁ + ((-Real.log f + Real.log f₁) /
    (-Real.log f₂ + Real.log f₁)) * (Real.log k₂ - Real.log k₁))

theorem exact_grid_interpolation_counterexample :
    interpWidth 1 2 (Real.exp (-1)) (Real.exp (-2)) (Real.exp (-(2*(3/4)))) / 2 =
      Real.sqrt 2 / 2 ∧
    interpWidth 2 3 (Real.exp (-2)) (Real.exp (-3)) (Real.exp (-(4*(3/4)))) / 4 =
      3/4 ∧ Real.sqrt 2 / 2 < 3/4 := by
  simp only [interpWidth, Real.log_exp, Real.log_one, zero_add, sub_zero, add_zero]
  constructor
  · norm_num
    rw [show 1 / 2 * Real.log 2 = Real.log 2 / 2 by ring,
      Real.exp_half, Real.exp_log (by norm_num : 0 < (2:ℝ))]
  constructor
  · norm_num
    exact Real.exp_log (by norm_num)
  · nlinarith [Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num),
      Real.sqrt_nonneg 2]

end
end CoRe.Exchange
