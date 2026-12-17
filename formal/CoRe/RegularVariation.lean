import Mathlib.Probability.Distributions.Beta
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! Population and finite-benchmark breadth asymptotics. -/

noncomputable section

open Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal BigOperators

namespace CoRe.RegularVariation

section Difficulty

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  {p : Ω → ℝ} (hp : Measurable p) (hr : ∀ᵐ x ∂μ, p x ∈ Icc 0 1)

def failure (n : ℕ) := ∫ x, (1 - p x) ^ n ∂μ

include hp hr

private theorem failure_integrable (n : ℕ) :
    Integrable (fun x => (1 - p x) ^ n) μ := by
  apply Integrable.of_bound ((measurable_const.sub hp).pow_const n).aestronglyMeasurable 1
  filter_upwards [hr] with x hx
  change ‖(1-p x)^n‖ ≤ 1
  rw [Real.norm_of_nonneg (pow_nonneg (by linarith [hx.2]) _)]
  exact pow_le_one₀ (by linarith [hx.2]) (by linarith [hx.1])

theorem failure_antitone : Antitone (failure μ (p := p)) := by
  intro k l h
  apply integral_mono_ae (failure_integrable μ hp hr l) (failure_integrable μ hp hr k)
  filter_upwards [hr] with x hx
  exact pow_le_pow_of_le_one (by linarith [hx.2]) (by linarith [hx.1]) h

theorem failure_tendsto_atom :
    Tendsto (failure μ (p := p)) atTop (𝓝 (μ.real {x | p x = 0})) := by
  have hm : MeasurableSet {x | p x = 0} := measurableSet_eq_fun hp measurable_const
  rw [← integral_indicator_one hm]
  apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
  · exact fun n => ((measurable_const.sub hp).pow_const n).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [hr] with x hx
    rw [Real.norm_of_nonneg (pow_nonneg (by linarith [hx.2]) _)]
    exact pow_le_one₀ (by linarith [hx.2]) (by linarith [hx.1])
  · filter_upwards [hr] with x hx
    by_cases h : p x = 0
    · simp [Set.indicator, h, tendsto_const_nhds]
    · simpa [Set.indicator, h] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1-p x)
          (by linarith [hx.2]) (by have := lt_of_le_of_ne hx.1 (Ne.symm h); linarith))

/-- The estimate covers arbitrary finite weighted benchmarks and any larger population with
the same gap in its positive support. -/
theorem benchmark_exponential {c : ℝ} (hc : c ∈ Icc 0 1)
    (hgap : ∀ᵐ x ∂μ, p x = 0 ∨ c ≤ p x) (n : ℕ) :
    0 ≤ failure μ (p := p) n - μ.real {x | p x = 0} ∧
    failure μ (p := p) n - μ.real {x | p x = 0} ≤ (1 - c)^n := by
  have hm : MeasurableSet {x | p x = 0} := measurableSet_eq_fun hp measurable_const
  let I := ({x | p x = 0} : Set Ω).indicator (fun _ => (1 : ℝ))
  have hi : Integrable I μ := (integrable_const _).indicator hm
  have heq : failure μ (p := p) n - μ.real {x | p x = 0} =
      ∫ x, ((1-p x)^n - I x) ∂μ := by
    rw [integral_sub (failure_integrable μ hp hr n) hi, failure]
    simp [I, integral_indicator_const, hm]
  rw [heq]
  have hbox : ∀ᵐ x ∂μ, 0 ≤ (1-p x)^n - I x ∧ (1-p x)^n - I x ≤ (1-c)^n := by
    filter_upwards [hr,hgap] with x hx hg
    by_cases h : p x = 0
    · simp [I, h, Set.indicator, pow_nonneg (by linarith [hc.2] : 0 ≤ 1-c)]
    · simp only [I, Set.indicator, mem_setOf_eq, h, if_false, sub_zero]
      exact ⟨pow_nonneg (by linarith [hx.2]) _, pow_le_pow_left₀ (by linarith [hx.2])
        (by linarith [hg.resolve_left h]) _⟩
  refine ⟨integral_nonneg_of_ae (hbox.mono fun _ h => h.1), ?_⟩
  simpa using integral_mono_ae ((failure_integrable μ hp hr n).sub hi)
    (integrable_const ((1-c)^n)) (hbox.mono fun _ h => h.2)

end Difficulty

private theorem beta_expectation {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : ℝ → ℝ) :
    ∫ x, f x ∂betaMeasure a b = ∫ x, betaPDFReal a b x * f x := by
  change (∫ x, f x ∂volume.withDensity (fun x => ENNReal.ofReal (betaPDFReal a b x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    ((measurable_betaPDFReal (α := a) (β := b)).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  have h : 0 ≤ betaPDFReal a b x := by
    by_cases h : 0 < x ∧ x < 1
    · exact (betaPDFReal_pos h.1 h.2 ha hb).le
    · simp [betaPDFReal,h]
  simp [betaPDF, ENNReal.toReal_ofReal h, smul_eq_mul]

theorem beta_moment {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (∫ x, (1-x)^n ∂betaMeasure a b) = beta a (b+n) / beta a b := by
  have hb' : 0 < b + n := by positivity
  letI := isProbabilityMeasureBeta ha hb'
  have hnorm := beta_expectation ha hb' (fun _ => 1)
  simp only [integral_const, probReal_univ, one_smul, mul_one] at hnorm
  rw [beta_expectation ha hb]
  calc
    _ = ∫ x, (beta a (b+n) / beta a b) * betaPDFReal a (b+n) x := by
      apply integral_congr_ae
      filter_upwards with x
      by_cases h : 0 < x ∧ x < 1
      · simp only [betaPDFReal, if_pos h]
        have e : b + ↑n - 1 = (b-1) + n := by ring
        rw [e, Real.rpow_add (by linarith [h.2]), Real.rpow_natCast]
        field_simp [(beta_pos ha hb).ne', (beta_pos ha hb').ne']
      · simp [betaPDFReal, h]
    _ = _ := by rw [integral_const_mul, ← hnorm, mul_one]

private theorem gamma_nat_shift {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Real.Gamma (s+n) = Real.Gamma s * ∏ j ∈ Finset.range n, (s+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity), ih, Finset.prod_range_succ]
    ring

/-- Euler's Gamma limit gives the coefficient for all positive real `a,b`. -/
theorem beta_asymptotic {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n : ℕ => (n : ℝ)^a * ∫ x, (1-x)^n ∂betaMeasure a b)
      atTop (𝓝 (Real.Gamma (a+b) / Real.Gamma b)) := by
  have hG := (Real.GammaSeq_tendsto_Gamma (a+b)).div (Real.GammaSeq_tendsto_Gamma b)
    (Real.Gamma_pos_of_pos hb).ne'
  have hcor : Tendsto (fun n : ℕ => (a+b+n)/(b+n)) atTop (𝓝 1) := by
    have hn : Tendsto (fun n : ℕ => b + (n : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_left _ b tendsto_natCast_atTop_atTop
    have h := (hn.const_div_atTop a).add_const 1
    rw [zero_add] at h
    apply h.congr
    intro n
    field_simp [(show (b+(n:ℝ)) ≠ 0 by positivity)]
    ring
  simpa only [div_mul_eq_mul_div, mul_one] using (hG.mul hcor).congr' (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
    have hab := add_pos ha hb
    have hbP : 0 < ∏ j ∈ Finset.range n, (b + (j:ℝ)) := Finset.prod_pos fun _ _ => by positivity
    have habP : 0 < ∏ j ∈ Finset.range n, (a+b + (j:ℝ)) := Finset.prod_pos fun _ _ => by positivity
    have hbN : 0 < b + (n:ℝ) := by positivity
    change Real.GammaSeq (a+b) n / Real.GammaSeq b n * ((a+b+n)/(b+n)) = _
    rw [beta_moment ha hb]
    simp only [Real.GammaSeq, Finset.prod_range_succ, Real.rpow_add hnR]
    unfold beta
    rw [← add_assoc, gamma_nat_shift hb, gamma_nat_shift hab]
    field_simp [(Real.Gamma_pos_of_pos ha).ne', (Real.Gamma_pos_of_pos hb).ne',
      (Real.Gamma_pos_of_pos hab).ne', hbP.ne', habP.ne', hbN.ne',
      (show a+b+(n:ℝ) ≠ 0 by positivity), (Real.rpow_pos_of_pos hnR b).ne',
      (show (n.factorial:ℝ) ≠ 0 by positivity)]
    <;> ring)

/-- Under a pure lower-tail power, the minimum of `n` independent puzzles,
rescaled by `n^(1/a)`, has Weibull survival. -/
theorem minimum_scale (μ : Measure ℝ) [IsProbabilityMeasure μ] {a c : ℝ} (ha : 0 < a)
    (htail : Tendsto (fun u : ℝ => μ.real (Iic u) / u^a) (𝓝[>] 0) (𝓝 c))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => (Measure.pi (fun _ : Fin n => μ)).real
      {v | ∀ j, t * (n:ℝ)^(-(1/a)) < v j}) atTop (𝓝 (Real.exp (-c*t^a))) := by
  let v (n : ℕ) := t * (n:ℝ)^(-(1/a))
  have hone : 0 < 1/a := by positivity
  have hv : Tendsto v atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa [v] using ((tendsto_rpow_neg_atTop hone).comp tendsto_natCast_atTop_atTop).const_mul t
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact mul_pos ht (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
  have hnorm : ∀ᶠ n : ℕ in atTop, (n:ℝ) * v n ^ a = t^a := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
    dsimp only [v]
    rw [Real.mul_rpow ht.le (Real.rpow_nonneg hnR.le _), ← Real.rpow_mul hnR.le,
      show -(1/a)*a = -1 by field_simp, Real.rpow_neg_one]
    field_simp
  have hg : Tendsto (fun n : ℕ => (n:ℝ) * (-μ.real (Iic (v n)))) atTop (𝓝 (-c*t^a)) := by
    apply (((htail.comp hv).neg).mul_const (t^a)).congr'
    filter_upwards [hnorm, eventually_gt_atTop 0] with n he hn
    dsimp only [Function.comp_apply]
    have hvpos : 0 < v n := mul_pos ht (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)
    rw [← he]
    field_simp [(Real.rpow_pos_of_pos hvpos a).ne']
    <;> ring
  apply (Real.tendsto_one_add_pow_exp_of_tendsto hg).congr
  intro n
  have he : {w : Fin n → ℝ | ∀ j, v n < w j} = Set.pi univ (fun _ => Ioi (v n)) := by ext w; simp
  change (1 + -μ.real (Iic (v n)))^n = (Measure.pi (fun _ : Fin n => μ)).real {w | ∀ j, v n < w j}
  rw [he]
  simp only [Measure.real, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  have hcompl := probReal_compl_eq_one_sub (μ := μ) (s := Iic (v n)) measurableSet_Iic
  simpa only [compl_Iic, Measure.real, sub_eq_add_neg] using congrArg (fun u : ℝ => u^n) hcompl.symm

/-- The endpoint z=0 follows from the same lower-tail hypothesis, which
rules out an atom (or any probability mass to the left) at zero. -/
theorem minimum_scale_nonnegative (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a c : ℝ} (ha : 0 < a)
    (htail : Tendsto (fun u : ℝ => μ.real (Iic u) / u^a) (𝓝[>] 0) (𝓝 c))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => (Measure.pi (fun _ : Fin n => μ)).real
      {v | ∀ j, t * (n:ℝ)^(-(1/a)) < v j}) atTop (𝓝 (Real.exp (-c*t^a))) := by
  rcases ht.eq_or_lt with h|h
  · subst t
    have hp : Tendsto (fun u : ℝ => u ^ a) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow ha.ne'] using
        (((Real.continuous_rpow_const ha.le).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
    have h0 : Tendsto (fun u : ℝ => μ.real (Iic u)) (𝓝[>] 0) (𝓝 0) := by
      have hprod := htail.mul hp
      rw [mul_zero] at hprod
      apply hprod.congr'
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hu a).ne'
    have hz : μ.real (Iic 0) = 0 := by
      apply le_antisymm _ measureReal_nonneg
      apply le_of_tendsto_of_tendsto tendsto_const_nhds h0
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact measureReal_mono (Iic_subset_Iic.mpr hu.le)
    have hone : μ.real (Ioi 0) = 1 := by
      simpa [hz] using probReal_compl_eq_one_sub (μ := μ) (s := Iic 0) measurableSet_Iic
    have p (n : ℕ) : (Measure.pi (fun _ : Fin n => μ)).real
        {v | ∀ j, 0 < v j} = 1 := by
      have hset : {v : Fin n → ℝ | ∀ j, 0 < v j} = Set.pi univ (fun _ => Ioi 0) := by
        ext x; simp
      rw [hset]
      simpa [Measure.real, Measure.pi_pi, ENNReal.toReal_pow] using congrArg (fun u : ℝ => u^n) hone
    simp only [zero_mul, Real.zero_rpow ha.ne', mul_zero, Real.exp_zero, p]
    exact tendsto_const_nhds
  · exact minimum_scale μ ha htail h

end CoRe.RegularVariation
