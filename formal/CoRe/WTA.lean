import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! Finite winner-take-all selection on a fixed probability space. -/

namespace CoRe.WTA

open Filter Set MeasureTheory
open scoped BigOperators Topology ENNReal

noncomputable section

variable {ι Ω E : Type*} [Fintype ι] [Nonempty ι]

/-- Minimum over a nonempty set of candidate indices. -/
def best (a : ι → ℝ) : ℝ := Finset.univ.inf' Finset.univ_nonempty a

lemma best_le (a : ι → ℝ) (i : ι) : best a ≤ a i :=
  Finset.inf'_le _ (Finset.mem_univ i)

lemma le_best {a : ι → ℝ} {t : ℝ} (h : ∀ i, t ≤ a i) : t ≤ best a :=
  Finset.le_inf' _ _ (fun i _ ↦ h i)

lemma best_attained (a : ι → ℝ) : ∃ i, best a = a i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty a
  exact ⟨i, hi⟩

lemma best_lipschitz_bound {a b : ι → ℝ} {c : ℝ} (h : ∀ i, |a i - b i| ≤ c) :
    |best a - best b| ≤ c := by
  obtain ⟨i, hi⟩ := best_attained a
  obtain ⟨j, hj⟩ := best_attained b
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (h i)).1, best_le b i],
    by linarith [(abs_le.mp (h j)).2, best_le a j]⟩

section Derivative

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem exact_replay_derivative (a : ι → E → ℝ) (x : E) (j : ι) (D : E →L[ℝ] ℝ)
    (hc : ∀ i, ContinuousAt (a i) x) (hj : ∀ i, i ≠ j → a j x < a i x)
    (hd : HasFDerivAt (a j) D x) :
    HasFDerivAt (fun y ↦ best (fun i ↦ a i y)) D x := by
  apply hd.congr_of_eventuallyEq
  have h : ∀ᶠ y in 𝓝 x, ∀ i, a j y ≤ a i y := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i = j
    · subst i
      exact .of_forall fun _ ↦ le_rfl
    · exact ((hc j).eventually_lt (hc i) (hj i hi)).mono fun _ hy ↦ hy.le
  exact h.mono fun y hy ↦ le_antisymm (best_le _ j) (le_best hy)

variable [MeasurableSpace Ω]

/-- The frozen law may be dependent. Domination is assumed for the individual branches,
and is proved for their minimum. -/
theorem frozen_risk_derivative (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : ι → E → Ω → ℝ) (j : Ω → ι) (D : Ω → E →L[ℝ] ℝ)
    (x : E) (s : Set E) (B : Ω → ℝ) (hs : s ∈ 𝓝 x)
    (hm : ∀ y ∈ s, ∀ i, Measurable (a i y))
    (h0 : Integrable (fun w ↦ best (fun i ↦ a i x w)) μ)
    (hD : AEStronglyMeasurable D μ) (hB : Integrable B μ)
    (hl : ∀ᵐ w ∂μ, ∀ y ∈ s, ∀ i, |a i y w - a i x w| ≤ B w * ‖y - x‖)
    (hc : ∀ᵐ w ∂μ, ∀ i, ContinuousAt (fun y ↦ a i y w) x)
    (hj : ∀ᵐ w ∂μ, ∀ i, i ≠ j w → a (j w) x w < a i x w)
    (hd : ∀ᵐ w ∂μ, HasFDerivAt (fun y ↦ a (j w) y w) (D w) x) :
    Integrable D μ ∧ HasFDerivAt (fun y ↦ ∫ w, best (fun i ↦ a i y w) ∂μ) (∫ w, D w ∂μ) x := by
  refine hasFDerivAt_integral_of_dominated_loc_of_lip' hs ?_ h0 hD ?_ hB ?_
  · intro y hy
    simp only [best, Finset.inf'_univ_eq_ciInf]
    exact (Measurable.iInf (hm y hy)).aestronglyMeasurable
  · filter_upwards [hl] with w hw
    intro y hy
    exact best_lipschitz_bound (hw y hy)
  · filter_upwards [hc, hj, hd] with w hcw hjw hdw
    exact exact_replay_derivative (fun i y ↦ a i y w) x (j w) _ hcw hjw hdw

end Derivative

section Iid
variable [MeasurableSpace Ω]

abbrev iidLaw (μ : Measure Ω) (k : ℕ) : Measure (Fin k → Ω) := Measure.pi (fun _ ↦ μ)

def survival (μ : Measure Ω) (L : Ω → ℝ) (y : ℝ) : ℝ := μ.real {w | y < L w}
def distribution (μ : Measure Ω) (L : Ω → ℝ) (y : ℝ) : ℝ := μ.real {w | L w ≤ y}

theorem survival_eq_one_sub (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Ω → ℝ)
    (hL : Measurable L) (y : ℝ) : survival μ L y = 1 - distribution μ L y := by
  have h : {w | y < L w} = {w | L w ≤ y}ᶜ := by ext; simp
  simp [survival, distribution, h, measureReal_compl (measurableSet_le hL measurable_const)]

/-- Product rectangles give the strict tail even in the presence of atoms. -/
theorem iid_minimum_tail (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Ω → ℝ)
    (n : ℕ) (y : ℝ) :
    (iidLaw μ (n+1)).real {v | y < best (fun i ↦ L (v i))} = survival μ L y ^ (n+1) := by
  have h : {v : Fin (n+1) → Ω | y < best (fun i ↦ L (v i))} =
      Set.univ.pi (fun _ ↦ {w | y < L w}) := by
    ext v
    simp [best, Finset.lt_inf'_iff]
  simp [iidLaw, survival, h, measureReal_def, Measure.pi_pi, ENNReal.toReal_pow]

def iidRisk (μ : Measure Ω) (L : Ω → ℝ) (n : ℕ) : ℝ :=
  ∫ v, best (fun i : Fin (n+1) ↦ L (v i)) ∂iidLaw μ (n+1)

lemma integrable_best_iid (μ : Measure Ω) [IsProbabilityMeasure μ] {L : Ω → ℝ}
    (hm : Measurable L) (hi : Integrable L μ) (hn : ∀ w, 0 ≤ L w) (n : ℕ) :
    Integrable (fun v : Fin (n+1) → Ω ↦ best (fun i ↦ L (v i))) (iidLaw μ (n+1)) := by
  have h0 := (measurePreserving_eval (fun _ : Fin (n+1) ↦ μ) 0).integrable_comp_of_integrable hi
  apply h0.mono'
  · simp only [best, Finset.inf'_univ_eq_ciInf]
    exact (Measurable.iInf fun i ↦ hm.comp (measurable_pi_apply i)).aestronglyMeasurable
  · apply ae_of_all
    intro v
    rw [Real.norm_eq_abs, abs_of_nonneg (le_best fun i ↦ hn (v i))]
    exact best_le _ 0

theorem iid_risk_survival (μ : Measure Ω) [IsProbabilityMeasure μ] {L : Ω → ℝ}
    (hm : Measurable L) (hi : Integrable L μ) (hn : ∀ w, 0 ≤ L w) (n : ℕ) :
    iidRisk μ L n = ∫ y in Ioi 0, survival μ L y ^ (n+1) := by
  unfold iidRisk
  rw [(integrable_best_iid μ hm hi hn n).integral_eq_integral_meas_lt
    (ae_of_all _ fun v ↦ le_best fun i ↦ hn (v i))]
  simp only [iid_minimum_tail]

lemma integrable_survival (μ : Measure Ω) [IsProbabilityMeasure μ] {L : Ω → ℝ}
    (hi : Integrable L μ) (hn : ∀ w, 0 ≤ L w) :
    IntegrableOn (survival μ L) (Ioi 0) := by
  apply integrable_toReal_of_lintegral_ne_top
  · have ha : Antitone (fun y : ℝ ↦ μ {w | y < L w}) := fun _ _ h ↦ measure_mono (fun _ ht ↦ lt_of_le_of_lt h ht)
    exact ha.measurable.aemeasurable
  · rw [← lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hn) hi.aemeasurable]
    exact hi.lintegral_lt_top.ne

lemma integrable_survival_pow (μ : Measure Ω) [IsProbabilityMeasure μ] {L : Ω → ℝ}
    (hi : Integrable L μ) (hn : ∀ w, 0 ≤ L w) (n : ℕ) :
    IntegrableOn (fun y ↦ survival μ L y ^ (n+1)) (Ioi 0) := by
  have hanti : Antitone (survival μ L) := fun _ _ h ↦ measureReal_mono (fun _ ht ↦ lt_of_le_of_lt h ht)
  apply (integrable_survival μ hi hn).mono' (hanti.measurable.pow_const _).aestronglyMeasurable
  apply ae_of_all
  intro y
  have hn' : 0 ≤ survival μ L y := ENNReal.toReal_nonneg
  have hl : survival μ L y ≤ 1 := measureReal_le_one
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hn' _), pow_succ]
  simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ hn' hl (n := n)) hn'

/-- Here n counts the competitors beside the first candidate, so K = n+1.
Finite mean of one candidate supplies integrability of every displayed risk and kernel. -/
theorem iid_increment (μ : Measure Ω) [IsProbabilityMeasure μ] {L : Ω → ℝ}
    (hm : Measurable L) (hi : Integrable L μ) (hn : ∀ w, 0 ≤ L w) (n : ℕ) :
    iidRisk μ L n - iidRisk μ L (n+1) =
      ∫ y in Ioi 0, survival μ L y ^ (n+1) * distribution μ L y := by
  rw [iid_risk_survival μ hm hi hn n, iid_risk_survival μ hm hi hn (n+1),
    ← integral_sub (integrable_survival_pow μ hi hn n) (integrable_survival_pow μ hi hn (n+1))]
  apply integral_congr_ae
  apply ae_of_all
  intro y
  simp only [pow_succ (survival μ L y) (n+1)]
  have := survival_eq_one_sub μ L hm y
  nlinarith [congrArg (fun z ↦ survival μ L y ^ (n+1) * z) this]

theorem iid_diminishing_increments (μ : Measure Ω) [IsProbabilityMeasure μ] {L : Ω → ℝ}
    (hm : Measurable L) (hi : Integrable L μ) (hn : ∀ w, 0 ≤ L w) (n : ℕ) :
    0 ≤ iidRisk μ L n - iidRisk μ L (n+1) ∧
    iidRisk μ L (n+1) - iidRisk μ L (n+2) ≤ iidRisk μ L n - iidRisk μ L (n+1) := by
  have hk (k : ℕ) : IntegrableOn (fun y ↦ survival μ L y ^ (k+1) * distribution μ L y) (Ioi 0) := by
    convert (integrable_survival_pow μ hi hn k).sub (integrable_survival_pow μ hi hn (k+1)) using 1
    ext y
    change _ = survival μ L y ^ (k+1) - survival μ L y ^ ((k+1)+1)
    rw [pow_succ _ (k+1), survival_eq_one_sub μ L hm y]
    ring
  rw [iid_increment μ hm hi hn n, iid_increment μ hm hi hn (n+1)]
  constructor
  · exact integral_nonneg fun y ↦ mul_nonneg (pow_nonneg ENNReal.toReal_nonneg _) ENNReal.toReal_nonneg
  · apply integral_mono (hk (n+1)) (hk n)
    intro y
    have h₁ : survival μ L y ≤ 1 := measureReal_le_one
    have h₀ : 0 ≤ survival μ L y := ENNReal.toReal_nonneg
    apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
    rw [pow_succ _ (n+1)]
    exact mul_le_of_le_one_right (pow_nonneg h₀ _) h₁

/-- Arbitrary dependence, including ties. Integrability here is that of the two minima. -/
theorem dependent_risk_monotone (μ : Measure Ω) {a : Ω → ι → ℝ} {b : Ω → ℝ}
    (h₁ : Integrable (fun w ↦ best (a w)) μ)
    (h₂ : Integrable (fun w ↦ min (best (a w)) (b w)) μ) :
    (∫ w, min (best (a w)) (b w) ∂μ) ≤ ∫ w, best (a w) ∂μ :=
  integral_mono h₂ h₁ fun _ ↦ min_le_left _ _

theorem dependent_risk_monotone_extended (μ : Measure Ω) (a : Ω → ι → ℝ) (b : Ω → ℝ) :
    (∫⁻ w, ENNReal.ofReal (min (best (a w)) (b w)) ∂μ) ≤
      ∫⁻ w, ENNReal.ofReal (best (a w)) ∂μ :=
  lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)

/-- Probability of the crossing event for the next independent candidate. -/
theorem iid_increment_event (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Ω → ℝ)
    (n : ℕ) (y : ℝ) :
    (μ.prod (iidLaw μ (n+1))).real
      ({w | L w ≤ y} ×ˢ {v | y < best (fun i ↦ L (v i))}) =
      survival μ L y ^ (n+1) * distribution μ L y := by
  rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, mul_comm]
  exact congrArg (· * distribution μ L y) (iid_minimum_tail μ L n y)


end Iid

def partition (a : ι → ℝ) : ℝ := ∑ i, Real.exp (-a i)
def likelihood (a : ι → ℝ) : ℝ := partition a / Fintype.card ι
def weight (a : ι → ℝ) (i : ι) : ℝ := Real.exp (-a i) / partition a

lemma partition_pos (a : ι → ℝ) : 0 < partition a :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

lemma exp_le_partition (a : ι → ℝ) (i : ι) : Real.exp (-a i) ≤ partition a :=
  Finset.single_le_sum (fun j _ ↦ (Real.exp_pos (-a j)).le) (Finset.mem_univ i)

lemma likelihood_pos (a : ι → ℝ) : 0 < likelihood a :=
  div_pos (partition_pos a) (Nat.cast_pos.mpr Fintype.card_pos)

theorem likelihood_sandwich (a : ι → ℝ) :
    best a ≤ -Real.log (likelihood a) ∧
    -Real.log (likelihood a) ≤ best a + Real.log (Fintype.card ι) := by
  have hK : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨j, hj⟩ := best_attained a
  have upper : partition a ≤ Fintype.card ι * Real.exp (-best a) := by
    simpa [partition] using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ ↦ Real.exp_le_exp.mpr (neg_le_neg (best_le a i)))
  have ll := Real.log_le_log (likelihood_pos a) ((div_le_iff₀ hK).mpr (by linarith [upper]) :
    likelihood a ≤ Real.exp (-best a))
  have hh := Real.log_le_log (Real.exp_pos (-a j)) (exp_le_partition a j)
  rw [Real.log_exp] at ll hh
  rw [likelihood, Real.log_div (partition_pos a).ne' hK.ne'] at *
  constructor <;> linarith

lemma sum_weights (a : ι → ℝ) : ∑ i, weight a i = 1 := by
  simp only [weight, ← Finset.sum_div]
  exact div_self (partition_pos a).ne'

/-- Any lower bound on the total-loss gap to the remaining candidates suffices. -/
theorem softmax_one_hot [DecidableEq ι] (a : ι → ℝ) (j : ι) (γ : ℝ) (hγ : ∀ i, i ≠ j → γ ≤ a i - a j) :
    (∑ i, |weight a i - (if i = j then 1 else 0)|) ≤
      2 * ((Fintype.card ι : ℝ) - 1) * Real.exp (-γ) := by
  classical
  have hb (i : ι) : 0 ≤ weight a i := (div_pos (Real.exp_pos _) (partition_pos a)).le
  have hj : weight a j ≤ 1 := (div_le_one (partition_pos a)).mpr (exp_le_partition a j)
  have hrest (i : ι) (hi : i ≠ j) : weight a i ≤ Real.exp (-γ) := calc
    weight a i ≤ Real.exp (-a i) / Real.exp (-a j) :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le (Real.exp_pos _) (exp_le_partition _ _)
    _ = Real.exp (-a i - -a j) := (Real.exp_sub ..).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith [hγ i hi])
  let s := Finset.univ.erase j
  have hr : ∑ i ∈ s, weight a i + weight a j = 1 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ _), sum_weights]
  have ht : ∑ i ∈ s, weight a i ≤ ((Fintype.card ι : ℝ) - 1) * Real.exp (-γ) := by
    have hs : (s.card : ℝ) = (Fintype.card ι : ℝ) - 1 := by
      dsimp [s]
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Nat.cast_sub (Nat.succ_le_of_lt Fintype.card_pos)]
      norm_num
    calc
      _ ≤ ∑ _i ∈ s, Real.exp (-γ) := Finset.sum_le_sum fun i hi ↦ hrest i (Finset.ne_of_mem_erase hi)
      _ = _ := by simp [hs]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
  change (∑ i ∈ s, _) + _ ≤ _
  have he : (∑ i ∈ s, |weight a i - (if i = j then 1 else 0)|) = ∑ i ∈ s, weight a i := by
    apply Finset.sum_congr rfl
    intro i hi
    simp [Finset.ne_of_mem_erase (show i ∈ Finset.univ.erase j from hi), abs_of_nonneg (hb i)]
  rw [he, if_pos rfl, abs_of_nonpos (sub_nonpos.mpr hj)]
  linarith

theorem likelihood_derivative [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ι → E → ℝ) (D : ι → E →L[ℝ] ℝ) (x : E) (ha : ∀ i, HasFDerivAt (a i) (D i) x) :
    HasFDerivAt (fun y ↦ -Real.log (likelihood (fun i ↦ a i y)))
      (∑ i, weight (fun t ↦ a t x) i • D i) x := by
  let A := fun y ↦ partition (fun i ↦ a i y)
  have hA : HasFDerivAt A (∑ i, Real.exp (-a i x) • (-D i)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (ha i).neg.exp
  have hK : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have he : (fun y ↦ -Real.log (likelihood (fun i ↦ a i y))) =
      fun y ↦ Real.log (Fintype.card ι) - Real.log (A y) := by
    funext y
    simp [likelihood, A, Real.log_div (partition_pos _).ne' hK]
  rw [he]
  convert (hasFDerivAt_const (Real.log (Fintype.card ι)) x).sub
    (hA.log (partition_pos _).ne') using 1
  all_goals first | rfl | (simp [Pi.sub_def, Finset.smul_sum, ← Finset.sum_neg_distrib, smul_neg, smul_smul, weight, div_eq_inv_mul, A, mul_comm])

/-- Jensen on the log-likelihood via the globally convex exponential. -/
theorem jensen_neg_log [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → ℝ) (hp : ∀ w, 0 < p w) (hi : Integrable p μ)
    (hlog : Integrable (fun w ↦ Real.log (p w)) μ) :
    -Real.log (∫ w, p w ∂μ) ≤ ∫ w, -Real.log (p w) ∂μ := by
  have h : Integrable (Real.exp ∘ fun w ↦ Real.log (p w)) μ := by
    simpa [Function.comp_def, Real.exp_log (hp _)] using hi
  have hj := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (μ := μ) (f := fun w ↦ Real.log (p w)) (ae_of_all _ fun _ ↦ Set.mem_univ _) hlog h
  simp only [Function.comp_apply, Real.exp_log (hp _)] at hj
  have hh := Real.log_le_log (Real.exp_pos _) hj
  rw [Real.log_exp] at hh
  simpa only [integral_neg, neg_le_neg_iff] using hh

/-- Equal marginal expected likelihoods suffice for the first expected likelihood bound. -/
theorem expected_likelihood [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a : Ω → ι → ℝ) (p₀ : ℝ) (hE : ∀ i, (∫ w, Real.exp (-a w i) ∂μ) = p₀)
    (hi : ∀ i, Integrable (fun w ↦ Real.exp (-a w i)) μ)
    (hlog : Integrable (fun w ↦ Real.log (likelihood (a w))) μ)
    (hmin : Integrable (fun w ↦ best (a w)) μ) :
    -Real.log p₀ ≤ ∫ w, -Real.log (likelihood (a w)) ∂μ ∧
    (∫ w, -Real.log (likelihood (a w)) ∂μ) ≤ (∫ w, best (a w) ∂μ) + Real.log (Fintype.card ι) := by
  have hK : (Fintype.card ι : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hli : Integrable (fun w ↦ likelihood (a w)) μ :=
    (integrable_finsetSum _ (fun i _ ↦ hi i)).div_const _
  have he : (∫ w, likelihood (a w) ∂μ) = p₀ := by
    simp only [likelihood, partition, integral_div, integral_finsetSum _ (fun i _ ↦ hi i), hE,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  constructor
  · rw [← he]
    exact jensen_neg_log μ _ (fun w ↦ likelihood_pos (a w)) hli hlog
  · have hh := integral_mono hlog.neg (hmin.add (integrable_const (Real.log (Fintype.card ι))))
      (fun w ↦ (likelihood_sandwich (a w)).2)
    simpa [integral_add hmin (integrable_const (Real.log (Fintype.card ι)))] using hh

end
end CoRe.WTA

