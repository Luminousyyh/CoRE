import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.Tactic

/-! Selection on an arbitrary probability space with an explicit observation sigma-field. -/

namespace CoRe.Selection

open Set Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

/-- Conditional Bernoulli cross-entropy. Actual scores lie strictly between zero and one. -/
def bce (a p : ℝ) : ℝ := -(a * Real.log p + (1-a) * Real.log (1-p))

/-- Endpoint convention is supplied by x log x = 0 for x = 0. -/
def bernoulliKL (a p : ℝ) : ℝ := bce a p - bce a a

theorem excess_bce (a p : ℝ) : bce a p = bce a a + bernoulliKL a p := by
  unfold bernoulliKL
  ring

private lemma kl_derivative (a x : ℝ) (hx : x ∈ Ioo 0 1) :
    HasDerivAt (fun p ↦ bernoulliKL a p - 2*(a-p)^2)
      ((x-a) * ((2*x-1)^2 / (x*(1-x)))) x := by
  have hx₀ := hx.1.ne'
  have hx₁ : 1-x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hid := hasDerivAt_id x
  have hc := (hasDerivAt_const x (1 : ℝ)).sub hid
  have h₁ := (Real.hasDerivAt_log hx₀).const_mul a
  have h₂ := (hc.log hx₁).const_mul (1-a)
  have h₃ := (((hasDerivAt_const x a).sub hid).pow 2).const_mul 2
  convert (((h₁.add h₂).neg.sub_const (bce a a)).sub h₃) using 1
  all_goals try rfl
  all_goals simp only [Pi.sub_apply, Pi.pow_apply, id_eq, Nat.reduceSub, pow_one, Nat.cast_ofNat, zero_sub] <;> field_simp [hx₀,hx₁] <;> ring

private lemma pinsker_interior (a p : ℝ) (ha : a ∈ Ioo 0 1) (hp : p ∈ Ioo 0 1) :
    2*(a-p)^2 ≤ bernoulliKL a p := by
  let f := fun x ↦ bernoulliKL a x - 2*(a-x)^2
  let d := fun x : ℝ ↦ (x-a) * ((2*x-1)^2 / (x*(1-x)))
  have der (x : ℝ) (hx : x ∈ Ioo 0 1) : HasDerivAt f (d x) x := kl_derivative a x hx
  have hcoef (x : ℝ) (hx : x ∈ Ioo 0 1) : 0 ≤ (2*x-1)^2 / (x*(1-x)) :=
    div_nonneg (sq_nonneg _) (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2.le))
  have hfa : f a = 0 := by simp [f, bernoulliKL]
  suffices hf : f a ≤ f p by
    rw [hfa] at hf
    exact sub_nonneg.mp hf
  rcases le_total a p with hap | hpa
  · have hsub : Icc a p ⊆ Ioo 0 1 := fun _ hx ↦ ⟨lt_of_lt_of_le ha.1 hx.1, lt_of_le_of_lt hx.2 hp.2⟩
    have hmono : MonotoneOn f (Icc a p) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..)
      (fun x hx ↦ (der x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (der x (hsub (interior_subset hx))).hasDerivWithinAt)
      (fun x hx ↦ mul_nonneg (sub_nonneg.mpr (interior_subset hx).1) (hcoef x (hsub (interior_subset hx))))
    exact hmono ⟨le_rfl, hap⟩ ⟨hap, le_rfl⟩ hap
  · have hsub : Icc p a ⊆ Ioo 0 1 := fun _ hx ↦ ⟨lt_of_lt_of_le hp.1 hx.1, lt_of_le_of_lt hx.2 ha.2⟩
    have hanti : AntitoneOn f (Icc p a) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
      (fun x hx ↦ (der x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx ↦ (der x (hsub (interior_subset hx))).hasDerivWithinAt)
      (fun x hx ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (interior_subset hx).2)
        (hcoef x (hsub (interior_subset hx))))
    exact hanti ⟨le_rfl, hpa⟩ ⟨hpa, le_rfl⟩ hpa

/-- Pinsker's inequality for the explicit Bernoulli KL, including deterministic labels. -/
theorem bernoulli_pinsker {a p : ℝ} (ha : a ∈ Icc 0 1) (hp : p ∈ Ioo 0 1) :
    2*(a-p)^2 ≤ bernoulliKL a p := by
  have hcont : Continuous (fun a ↦ bernoulliKL a p) := by
    have h₁ := Real.continuous_mul_log
    have h₂ := Real.continuous_mul_log.comp (continuous_const.sub continuous_id :
      Continuous (fun a : ℝ ↦ 1-a))
    unfold bernoulliKL bce
    exact ((continuous_id.mul continuous_const).add ((continuous_const.sub continuous_id).mul
      continuous_const)).neg.sub (h₁.add h₂).neg
  apply le_on_closure (s := Ioo (0 : ℝ) 1) (fun a ha ↦ pinsker_interior a p ha hp)
    (by fun_prop) hcont.continuousOn
  rwa [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]

section Finite
variable {ι Ω : Type*} [Fintype ι] [Nonempty ι]

def maximum (a : ι → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty a

lemma le_maximum (a : ι → ℝ) (i : ι) : a i ≤ maximum a := Finset.le_sup' _ (Finset.mem_univ i)
lemma maximum_le (a : ι → ℝ) (b : ℝ) (h : ∀ i, a i ≤ b) : maximum a ≤ b :=
  Finset.sup'_le _ _ (fun i _ ↦ h i)
lemma maximum_attained (a : ι → ℝ) : ∃ i, maximum a = a i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty a
  exact ⟨i, hi⟩

theorem ranking_gap_sq (a p : ι → ℝ) (j : ι) (ha : ∀ i, a i ∈ Icc 0 1)
    (hp : ∀ i, p i ∈ Ioo 0 1) (hj : ∀ i, p i ≤ p j) :
    (maximum a - a j)^2 ≤ 2 * ∑ i, bernoulliKL (a i) (p i) := by
  let S := ∑ i, bernoulliKL (a i) (p i)
  have hkl (i : ι) := bernoulli_pinsker (ha i) (hp i)
  have hn (i : ι) : 0 ≤ bernoulliKL (a i) (p i) := by nlinarith [hkl i, sq_nonneg (a i-p i)]
  have hS : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ hn i
  have herr (i : ι) : |a i-p i| ≤ Real.sqrt (S/2) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    have hle : bernoulliKL (a i) (p i) ≤ S :=
      Finset.single_le_sum (fun t _ ↦ hn t) (Finset.mem_univ i)
    linarith [hkl i]
  obtain ⟨i, hi⟩ := maximum_attained a
  have hgap : maximum a - a j ≤ 2*Real.sqrt (S/2) := by
    rw [hi]
    linarith [(abs_le.mp (herr i)).2, (abs_le.mp (herr j)).1, hj i]
  have hsq := (sq_le_sq₀ (sub_nonneg.mpr (le_maximum a j)) (by positivity)).mpr hgap
  change _ ≤ 2*S
  nlinarith [Real.sq_sqrt (show 0 ≤ S/2 by positivity)]

variable [m : MeasurableSpace Ω]

lemma measurable_maximum {a : ι → Ω → ℝ} (ha : ∀ i, Measurable (a i)) :
    Measurable (fun w ↦ maximum (fun i ↦ a i w)) := by
  simp only [maximum, Finset.sup'_univ_eq_ciSup]
  exact Measurable.iSup ha

/-- Measurable cells express deterministic tie-breaking on the observation field. -/
lemma select_eq_sum [DecidableEq ι] (j : Ω → ι) (a : ι → Ω → ℝ) (w : Ω) :
    a (j w) w = ∑ i, ({w | j w = i} : Set Ω).indicator (a i) w := by
  simp [Set.indicator, eq_comm (a := j w)]

lemma selected_integrable (μ : Measure Ω) (j : Ω → ι) (a : ι → Ω → ℝ)
    (hj : ∀ i, MeasurableSet {w | j w = i}) (ha : ∀ i, Integrable (a i) μ) :
    Integrable (fun w ↦ a (j w) w) μ := by
  classical
  conv in fun w ↦ a (j w) w => intro w; rw [select_eq_sum j a w]
  exact integrable_finsetSum _ fun i _ ↦ (ha i).indicator (hj i)

/-- Pullback of conditional expectation through a random finite choice. -/
theorem selected_conditional_expectation (μ : Measure Ω) [IsProbabilityMeasure μ]
    {I : MeasurableSpace Ω} (hI : I ≤ m) (j : Ω → ι)
    (hj : ∀ i, MeasurableSet[I] {w | j w = i})
    (C : ι → Ω → ℝ) (hC : ∀ i, Integrable (C i) μ) :
    (∫ w, (μ[C (j w) | I]) w ∂μ) = ∫ w, C (j w) w ∂μ := by
  classical
  simp only [select_eq_sum j (fun i ↦ μ[C i | I]), select_eq_sum j C]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_condExp.indicator (hI _ (hj i))),
      integral_finsetSum _ (fun i _ ↦ (hC i).indicator (hI _ (hj i)))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (hI _ (hj i)), integral_indicator (hI _ (hj i))]
  exact setIntegral_condExp hI (hC i) (hj i)

lemma unit_integrable (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ)
    (hm : AEStronglyMeasurable f μ) (hb : ∀ᵐ w ∂μ, f w ∈ Icc 0 1) : Integrable f μ := by
  apply (integrable_const (μ := μ) (1 : ℝ)).mono' hm
  filter_upwards [hb] with w hw
  simpa [Real.norm_eq_abs, abs_of_nonneg hw.1] using hw.2

lemma cond_unit (μ : Measure Ω) [IsProbabilityMeasure μ] {I : MeasurableSpace Ω} (hI : I ≤ m)
    (C : Ω → ℝ) (hi : Integrable C μ) (hb : ∀ᵐ w ∂μ, C w ∈ Icc 0 1) :
    ∀ᵐ w ∂μ, (μ[C | I]) w ∈ Icc 0 1 := by
  have h₀ := condExp_mono (m := I) (integrable_const (μ := μ) (0 : ℝ)) hi (hb.mono fun _ h ↦ h.1)
  have h₁ := condExp_mono (m := I) hi (integrable_const (μ := μ) (1 : ℝ)) (hb.mono fun _ h ↦ h.2)
  rw [condExp_const hI] at h₀ h₁
  filter_upwards [h₀,h₁] with w hw hw'
  exact ⟨hw,hw'⟩

/-- The observation-relative information gap is nonnegative on the actual evaluation law. -/
theorem information_upper (μ : Measure Ω) [IsProbabilityMeasure μ] {I : MeasurableSpace Ω}
    (hI : I ≤ m) (C : ι → Ω → ℝ) (hC : ∀ i, Integrable (C i) μ)
    (hB : ∀ᵐ w ∂μ, ∀ i, C i w ∈ Icc 0 1) (hm : ∀ i, @Measurable Ω ℝ m _ (C i)) :
    (∫ w, maximum (fun i ↦ (μ[C i | I]) w) ∂μ) ≤ ∫ w, maximum (fun i ↦ C i w) ∂μ := by
  letI : MeasurableSpace Ω := m
  let M := fun w ↦ maximum (fun i ↦ C i w)
  have hMi : Integrable M μ := unit_integrable (m := m) μ _ (measurable_maximum (m := m) hm).aestronglyMeasurable <|
    hB.mono fun w hw ↦ ⟨(hw (Classical.arbitrary ι)).1.trans (le_maximum (fun i ↦ C i w) _), maximum_le _ _ fun i ↦ (hw i).2⟩
  have he (i : ι) : ∀ᵐ w ∂μ, (μ[C i | I]) w ≤ (μ[M | I]) w :=
    condExp_mono (hC i) hMi (ae_of_all _ fun w ↦ le_maximum (fun t ↦ C t w) i)
  have hb := ae_all_iff.mpr fun i ↦ cond_unit (m := m) μ hI (C i) (hC i) (hB.mono fun _ h ↦ h i)
  have hEi := unit_integrable (m := m) μ (fun w ↦ maximum (fun i ↦ (μ[C i | I]) w))
    (measurable_maximum (m := m) (fun i ↦ (stronglyMeasurable_condExp (m := I) (f := C i) (μ := μ)).measurable.mono hI le_rfl)).aestronglyMeasurable
    (hb.mono fun w hw ↦ ⟨(hw (Classical.arbitrary ι)).1.trans (le_maximum (fun t ↦ (μ[C t | I]) w) _), maximum_le _ _ fun i ↦ (hw i).2⟩)
  calc
    _ ≤ ∫ w, (μ[M | I]) w ∂μ := integral_mono_ae hEi integrable_condExp <|
      (ae_all_iff.mpr he).mono fun w hw ↦ maximum_le _ _ hw
    _ = _ := integral_condExp hI

theorem full_information (μ : Measure Ω) [IsProbabilityMeasure μ] {I : MeasurableSpace Ω}
    (hI : I ≤ m) (C : ι → Ω → ℝ) (hi : ∀ i, Integrable (C i) μ)
    (hm : ∀ i, StronglyMeasurable[I] (C i)) :
    (∫ w, maximum (fun i ↦ (μ[C i | I]) w) ∂μ) = ∫ w, maximum (fun i ↦ C i w) ∂μ := by
  simp only [condExp_of_stronglyMeasurable hI (hm _) (hi _)]

theorem decomposition (Q A V : ℝ) : Q = A - (A - V) - (V - Q) := by ring

/-- The bounded pathwise regret is integrable even if the log-loss excess has
infinite mean. The second conclusion uses its finite-mean hypothesis only. -/
theorem population_ranking (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a p : ι → Ω → ℝ) (j : Ω → ι) (ha : ∀ i, Measurable (a i))
    (hj : ∀ i, MeasurableSet {w | j w = i})
    (hunit : ∀ᵐ w ∂μ, ∀ i, a i w ∈ Icc 0 1)
    (hscore : ∀ᵐ w ∂μ, ∀ i, p i w ∈ Ioo 0 1)
    (hmax : ∀ᵐ w ∂μ, ∀ i, p i w ≤ p (j w) w) :
    let R := (∫ w, maximum (fun i ↦ a i w) ∂μ) - (∫ w, a (j w) w ∂μ)
    let S := fun w ↦ ∑ i, bernoulliKL (a i w) (p i w)
    R ∈ Icc 0 1 ∧ (Integrable S μ → R ≤ Real.sqrt (2 * ∫ w, S w ∂μ)) := by
  let M := fun w ↦ maximum (fun i ↦ a i w)
  let A := fun w ↦ a (j w) w
  let G := fun w ↦ M w - A w
  let S := fun w ↦ ∑ i, bernoulliKL (a i w) (p i w)
  have hM : ∀ᵐ w ∂μ, M w ∈ Icc 0 1 := hunit.mono fun w hw =>
    ⟨(hw (j w)).1.trans (le_maximum (fun i => a i w) (j w)), maximum_le _ _ fun i => (hw i).2⟩
  have hiM : Integrable M μ := unit_integrable μ M (measurable_maximum ha).aestronglyMeasurable hM
  have hiA : Integrable A μ := selected_integrable μ j a hj fun i =>
    unit_integrable μ _ (ha i).aestronglyMeasurable (hunit.mono fun w h => h i)
  have hG : ∀ᵐ w ∂μ, G w ∈ Icc 0 1 := by
    filter_upwards [hM, hunit] with w h h'
    exact ⟨sub_nonneg.mpr (le_maximum (fun i => a i w) (j w)), (sub_le_self _ (h' (j w)).1).trans h.2⟩
  have hiG : Integrable G μ := hiM.sub hiA
  have hi2 : Integrable (fun w => (G w)^2) μ :=
    unit_integrable μ _ (hiG.1.pow 2) (hG.mono fun w h => ⟨sq_nonneg _, pow_le_one₀ h.1 h.2⟩)
  change (∫ w, M w ∂μ) - (∫ w, A w ∂μ) ∈ Icc 0 1 ∧ _
  rw [← integral_sub hiM hiA]
  change (∫ w, G w ∂μ) ∈ Icc 0 1 ∧ (Integrable S μ → _)
  constructor
  · constructor
    · exact integral_nonneg_of_ae (hG.mono fun _ h => h.1)
    · simpa using integral_mono_ae hiG (integrable_const (μ := μ) (1:ℝ)) (hG.mono fun _ h => h.2)
  · intro hiS
    apply Real.le_sqrt_of_sq_le
    have jensen := (convexOn_pow (𝕜 := ℝ) 2).map_integral_le (f := G)
      (continuous_id.pow 2).continuousOn isClosed_Ici (hG.mono fun _ h => h.1) hiG hi2
    have sq_bound : ∀ᵐ w ∂μ, G w ^ 2 ≤ 2 * S w := by
      filter_upwards [hunit, hscore, hmax] with w u v b
      exact ranking_gap_sq (fun i => a i w) (fun i => p i w) (j w) u v b
    exact jensen.trans ((integral_mono_ae hi2 (hiS.const_mul 2) sq_bound).trans_eq
      (integral_const_mul 2 S))

/-- Removing the finite-cardinality normalization recovers 2 K Δ on the
same evaluation law. Nonintegrable excess remains extended-valued. -/
theorem mean_excess_scale (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Ω → ℝ) :
    2 * (Fintype.card ι : ℝ) * (∫ w, S w / Fintype.card ι ∂μ) = 2 * ∫ w, S w ∂μ := by
  rw [integral_div]
  field_simp [(Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card ι : ℝ)).ne']

/-- Full information/regret decomposition with the selector and Bayes probabilities
defined on the same observation field. The extended excess is integrated before
any conversion to reals; an infinite integral retains the unit bound. -/
theorem selector_law (μ : Measure Ω) [IsProbabilityMeasure μ] {I : MeasurableSpace Ω}
    (hI : I ≤ m) (C p : ι → Ω → ℝ) (j : Ω → ι) (hC : ∀ i, Integrable (C i) μ)
    (hm : ∀ i, @Measurable Ω ℝ m _ (C i)) (hB : ∀ᵐ w ∂μ, ∀ i, C i w ∈ Icc 0 1)
    (hp : ∀ i, Measurable[I] (p i)) (hscore : ∀ᵐ w ∂μ, ∀ i, p i w ∈ Ioo 0 1)
    (hj : ∀ i, MeasurableSet[I] {w | j w = i})
    (hmax : ∀ᵐ w ∂μ, ∀ i, p i w ≤ p (j w) w) :
    let a := fun i => μ[C i | I]
    let Q := ∫ w, C (j w) w ∂μ
    let A := ∫ w, maximum (fun i => C i w) ∂μ
    let V := ∫ w, maximum (fun i => a i w) ∂μ
    let S := fun w => ∑ i, bernoulliKL (a i w) (p i w)
    let E := ∫⁻ w, ENNReal.ofReal (S w) ∂μ
    Q = A - (A-V) - (V-Q) ∧ 0 ≤ A-V ∧ V-Q ∈ Icc 0 1 ∧
      (E ≠ ⊤ → V-Q ≤ min 1 (Real.sqrt (2 * E.toReal))) := by
  letI : MeasurableSpace Ω := m
  let a := fun i => μ[C i | I]
  let S := fun w => ∑ i, bernoulliKL (a i w) (p i w)
  have ha (i : ι) : Measurable (a i) :=
    (stronglyMeasurable_condExp (m := I) (f := C i) (μ := μ)).measurable.mono hI le_rfl
  have hb : ∀ᵐ w ∂μ, ∀ i, a i w ∈ Icc 0 1 := ae_all_iff.mpr fun i =>
    cond_unit μ hI (C i) (hC i) (hB.mono fun w h => h i)
  have hs : Measurable S := by
    unfold S bernoulliKL bce
    have hpm (i : ι) : Measurable (p i) := (hp i).mono hI le_rfl
    fun_prop
  have hn : ∀ᵐ w ∂μ, 0 ≤ S w := by
    filter_upwards [hb,hscore] with w b s
    apply Finset.sum_nonneg
    intro i _
    nlinarith [bernoulli_pinsker (b i) (s i), sq_nonneg (a i w - p i w)]
  have r := population_ranking μ a p j ha (fun i => hI _ (hj i)) hb hscore hmax
  have e := selected_conditional_expectation μ hI j hj C hC
  dsimp only at r ⊢
  change (∫ w, a (j w) w ∂μ) = _ at e
  rw [← e]
  refine ⟨decomposition _ _ _, sub_nonneg.mpr (information_upper μ hI C hC hB hm), r.1, ?_⟩
  intro hfin
  have hi := (lintegral_ofReal_ne_top_iff_integrable hs.aestronglyMeasurable hn).mp hfin
  refine le_min r.1.2 ?_
  rw [← integral_eq_lintegral_of_nonneg_ae hn hs.aestronglyMeasurable]
  exact r.2 hi

end Finite
end
end CoRe.Selection
