import CoRe.WTA
import CoRe.Coverage
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

noncomputable section
open MeasureTheory Set Finset ProbabilityTheory
open scoped Topology ENNReal BigOperators

namespace CoRe.PoolRisk

def correct (l : ℝ) : Prop := 1 - Real.exp (-l) ≤ Real.exp (-l)

theorem binary_decoding (l : ℝ) : correct l ↔ l ≤ Real.log 2 := by
  unfold correct
  rw [Real.exp_neg]
  have hp := Real.exp_pos l
  rw [show 1 - (Real.exp l)⁻¹ ≤ (Real.exp l)⁻¹ ↔ Real.exp l ≤ 2 by
    constructor
    · intro h
      have : 1 ≤ (2:ℝ)/Real.exp l := by rw [div_eq_mul_inv]; linarith
      simpa using (le_div_iff₀ hp).mp this
    · intro h
      have : 1 ≤ (2:ℝ)/Real.exp l := (le_div_iff₀ hp).mpr (by simpa using h)
      rw [div_eq_mul_inv] at this; linarith]
  exact (Real.le_log_iff_exp_le (by norm_num)).symm

def mix : unitInterval := ⟨3/10,by constructor <;> norm_num⟩
def draw := bernoulliMeasure true false mix
instance : IsProbabilityMeasure draw := by unfold draw; infer_instance
def lossB (w : Bool) : ℝ := if w then 1/100 else 1
def lossA (_ : Bool) : ℝ := 1/5
def risk8 (loss : Bool → ℝ) := ∫ v, WTA.best (fun i => loss (v i)) ∂Measure.pi (fun _ : Fin 8 => draw)
def single (loss : Bool → ℝ) := draw.real {w | correct (loss w)}

/-- On precisely the binary predictor distributions in Appendix B, the
eight-way minimum loss improves even as one-chain correctness decreases. -/
theorem lower_risk_lower_single :
    risk8 lossA = 1/5 ∧ risk8 lossB = 1/100 + (99/100)*(7/10)^8 ∧
    single lossA = 1 ∧ single lossB = 3/10 ∧
    risk8 lossB < risk8 lossA ∧ single lossB < single lossA := by
  classical
  let P := Measure.pi (fun _ : Fin 8 => draw)
  let bad : Set (Fin 8 → Bool) := Set.univ.pi (fun _ => {false})
  have mb : MeasurableSet bad := MeasurableSet.univ_pi (fun _ => measurableSet_singleton _)
  have bp : draw.real {false} = 7/10 := by
    rw [draw,bernoulliMeasure_real_apply_of_notMem_of_mem mix (measurableSet_singleton _) (by decide) (by decide)]
    norm_num [mix]
  have bP : P.real bad = (7/10)^8 := by
    calc
      _ = (draw.real {false})^8 := by simp [P,bad,Measure.real,Measure.pi_pi]
      _ = _ := by rw [bp]
  have a : risk8 lossA = 1/5 := by
    have val (v : Fin 8 → Bool) : WTA.best (fun i => lossA (v i)) = 1/5 := by
      exact le_antisymm (WTA.best_le _ 0) (WTA.le_best fun _ => le_rfl)
    simp [risk8,val]
  have b : risk8 lossB = 1/100 + (99/100)*(7/10)^8 := by
    have val (v : Fin 8 → Bool) : WTA.best (fun i => lossB (v i)) =
        (1/100:ℝ) + bad.indicator (fun _ => (99/100:ℝ)) v := by
      by_cases hv : v ∈ bad
      · have val (i : Fin 8) : lossB (v i) = 1 := by have h := hv i (Set.mem_univ _); simp [lossB,Set.mem_singleton_iff.mp h]
        rw [Set.indicator_of_mem hv]
        have h' : WTA.best (fun i => lossB (v i)) = 1 := le_antisymm ((WTA.best_le _ 0).trans (val 0).le) (WTA.le_best fun i => (val i).ge)
        rw [h']; norm_num
      · have ex : ∃ i, v i = true := by
          by_contra! h
          exact hv (fun i _ => by cases e : v i <;> simp_all)
        obtain ⟨i,he⟩ := ex
        rw [Set.indicator_of_notMem hv,add_zero]
        apply le_antisymm ((WTA.best_le _ i).trans (by simp [lossB,he]))
        apply WTA.le_best
        intro k
        cases v k <;> norm_num [lossB]
    change (∫ v, WTA.best (fun i => lossB (v i)) ∂P) = _
    simp_rw [val]
    rw [integral_add (integrable_const _) ((integrable_const _).indicator mb),integral_indicator_const _ mb]
    simp [bP,smul_eq_mul,mul_comm]
  have sa : single lossA = 1 := by
    have h : {w | correct (lossA w)} = Set.univ := Set.eq_univ_of_forall fun _ => (binary_decoding _).mpr (by dsimp [lossA]; linarith [Real.log_two_gt_d9])
    rw [single,h,probReal_univ]
  have sb : single lossB = 3/10 := by
    have h : {w | correct (lossB w)} = {true} := by
      ext w
      change (correct (lossB w)) ↔ w = true
      rw [binary_decoding]
      cases w <;> norm_num [lossB] <;> linarith [Real.log_two_lt_d9,Real.log_two_gt_d9]
    rw [single,h,draw,bernoulliMeasure_real_apply_of_mem_of_notMem mix (measurableSet_singleton _) (by decide) (by decide)]
    rfl
  refine ⟨a,b,sa,sb,?_,?_⟩
  · rw [b,a]; norm_num
  · rw [sb,sa]; norm_num

theorem partial_pool {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {K : ℕ} (C : Fin (K+1) → Set Ω) (hm : ∀ k, MeasurableSet (C k)) :
    μ.real (⋂ k, C k) ≤ μ.real (C 0) ∧
    μ.real (⋃ k, C k) - μ.real (C 0) ≤ μ.real ((⋃ k, C k) \ (⋂ k, C k)) := by
  have hsub : (⋂ k, C k) ⊆ C 0 := iInter_subset _ _
  have many : C 0 ⊆ ⋃ k, C k := subset_iUnion _ _
  have hp := measureReal_mono (μ := μ) hsub
  refine ⟨hp,?_⟩
  rw [measureReal_sdiff (hsub.trans many) (MeasurableSet.iInter hm)]
  linarith


/-- A wrong greedy decode in a normalized categorical distribution assigns
at most one half to the true class, including a tie between two maximizers. -/
theorem wrong_token {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hn : ∑ i, p i = 1) {y j : ι} (hj : j ≠ y) (hwin : p y ≤ p j) :
    p y ≤ 1/2 := by
  have h : (∑ i ∈ ({j,y} : Finset ι), p i) ≤ ∑ i, p i :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hp i)
  rw [sum_pair hj,hn] at h
  linarith

/-- Finite cross-entropy loss is evaluated at positive true-class
probabilities. A single wrong token lower-bounds the *sum* over tokens. -/
theorem wrong_chain {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (p : Fin m → ι → ℝ) (y j : Fin m → ι)
    (hp : ∀ t i, 0 ≤ p t i) (hn : ∀ t, ∑ i, p t i = 1)
    (hy : ∀ t, 0 < p t (y t)) (hwin : ∀ t, p t (y t) ≤ p t (j t))
    (wrong : ∃ t, j t ≠ y t) : Real.log 2 ≤ ∑ t, -Real.log (p t (y t)) := by
  obtain ⟨t,ht⟩ := wrong
  have h := wrong_token (p t) (hp t) (hn t) ht (hwin t)
  have logh := Real.log_le_log (hy t) h
  rw [one_div,Real.log_inv] at logh
  apply (show Real.log 2 ≤ -Real.log (p t (y t)) by linarith).trans
  apply single_le_sum _ (mem_univ t)
  intro i _
  apply neg_nonneg.mpr (Real.log_nonpos (hy i).le _)
  exact (single_le_sum (fun k _ => hp i k) (mem_univ (y i))).trans (hn i).le

/-- Markov on the failed-pool indicator, with per-puzzle token counts.
The nonnegative dominating function is the total loss of the winning chain. -/
theorem token_bound_variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {k : ℕ}
    (m : Ω → ℕ) (p : (w : Ω) → Fin (k+1) → Fin (m w) → ι → ℝ)
    (y : (w : Ω) → Fin (m w) → ι) (j : (w : Ω) → Fin (k+1) → Fin (m w) → ι)
    (hp : ∀ w c t i, 0 ≤ p w c t i) (hn : ∀ w c t, ∑ i, p w c t i = 1)
    (hy : ∀ w c t, 0 < p w c t (y w t)) (hwin : ∀ w c t, p w c t (y w t) ≤ p w c t (j w c t))
    (bad : MeasurableSet {w | ∀ c, ∃ t, j w c t ≠ y w t})
    (hi : Integrable (fun w => WTA.best (fun c => ∑ t, -Real.log (p w c t (y w t)))) μ) :
    μ.real {w | ∀ c, ∃ t, j w c t ≠ y w t} ≤
      min 1 ((∫ w, WTA.best (fun c => ∑ t, -Real.log (p w c t (y w t))) ∂μ) / Real.log 2) := by
  classical
  let S := {w | ∀ c, ∃ t, j w c t ≠ y w t}
  have hm : MeasurableSet S := bad
  apply le_min measureReal_le_one
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
  have hle : ∀ w, S.indicator (fun _ => Real.log 2) w ≤
      WTA.best (fun c => ∑ t, -Real.log (p w c t (y w t))) := by
    intro w
    apply WTA.le_best
    intro c
    by_cases h : w ∈ S
    · rw [Set.indicator_of_mem h]
      exact wrong_chain _ _ _ (hp w c) (hn w c) (hy w c) (hwin w c) (h c)
    · rw [Set.indicator_of_notMem h]
      apply sum_nonneg
      intro t _
      exact neg_nonneg.mpr (Real.log_nonpos (hy w c t).le
        ((single_le_sum (fun i _ => hp w c t i) (mem_univ (y w t))).trans (hn w c t).le))
  have b := integral_mono ((integrable_const _).indicator hm) hi hle
  rwa [integral_indicator_const _ hm,smul_eq_mul] at b

theorem min_mean_loss_scale {ι : Type*} [Fintype ι] [Nonempty ι] (L : ι → ℝ)
    {m : ℕ} (hm : 0 < m) : WTA.best L = m * WTA.best (fun c => L c/m) := by
  obtain ⟨i,hi⟩ := WTA.best_attained L
  obtain ⟨j,hj⟩ := WTA.best_attained (fun c => L c/m)
  have hmp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  apply le_antisymm
  · rw [hj,show (m:ℝ)*(L j/m) = L j by field_simp]
    exact WTA.best_le _ _
  · have h := WTA.best_le (fun c => L c/m) i
    rw [hi]
    exact (le_div_iff₀ hmp).mp h |> fun h => by simpa [mul_comm] using h


/-- For constant positive token count the conditional expected minimum
*per-token* loss is averaged over the puzzle law. -/
theorem token_bound_fixed {Ω X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Fintype ι] [DecidableEq ι]
    (π : Measure X) [IsProbabilityMeasure π] (κ : Kernel X Ω) [IsMarkovKernel κ]
    {k m : ℕ} (hm : 0 < m) (p : Ω → Fin (k+1) → Fin m → ι → ℝ)
    (y : Ω → Fin m → ι) (j : Ω → Fin (k+1) → Fin m → ι)
    (hp : ∀ w c t i, 0 ≤ p w c t i) (hn : ∀ w c t, ∑ i, p w c t i = 1)
    (hy : ∀ w c t, 0 < p w c t (y w t)) (hwin : ∀ w c t, p w c t (y w t) ≤ p w c t (j w c t))
    (bad : MeasurableSet {w | ∀ c, ∃ t, j w c t ≠ y w t})
    (hi : Integrable (fun w => WTA.best (fun c => (∑ t, -Real.log (p w c t (y w t))) / m)) (κ ∘ₘ π)) :
    (κ ∘ₘ π).real {w | ∀ c, ∃ t, j w c t ≠ y w t} ≤ min 1
      (((m:ℝ) * ∫ x, ∫ w, WTA.best (fun c => (∑ t, -Real.log (p w c t (y w t))) / m) ∂κ x ∂π) / Real.log 2) := by
  let f (w : Ω) := WTA.best (fun c => (∑ t, -Real.log (p w c t (y w t))) / m)
  have scale (w : Ω) : WTA.best (fun c => ∑ t, -Real.log (p w c t (y w t))) = m * f w :=
    min_mean_loss_scale _ hm
  have it : Integrable (fun w => WTA.best (fun c => ∑ t, -Real.log (p w c t (y w t)))) (κ ∘ₘ π) := by
    simp_rw [scale]
    exact hi.const_mul m
  have h := token_bound_variable (κ ∘ₘ π) (fun _ => m) p y j hp hn hy hwin bad it
  have integ : (∫ w, f w ∂(κ ∘ₘ π)) = ∫ x, ∫ w, f w ∂κ x ∂π := by
    exact Kernel.integral_comp (η := κ) (κ := Kernel.const Unit π) (a := ()) hi
  simp_rw [scale] at h
  rw [integral_const_mul,integ] at h
  exact h


/-- The same two-point marginal losses under antithetic and independent
couplings. The incumbent has mean 11/20, but each coupling has its own
two-candidate minimum. -/
theorem antithetic :
    let h : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
    let μ := bernoulliMeasure true false h
    let f (w : Bool) : ℝ := if w then 1/5 else 9/10
    (∫ w, f w ∂μ) = 11/20 ∧ (∫ w, min (f w) (f (!w)) ∂μ) = 1/5 ∧
      (∫ z, min (f z.1) (f z.2) ∂μ.prod μ) = 3/8 ∧
      μ.map (fun w => !w) = μ := by
  let h : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
  let μ := bernoulliMeasure true false h
  let f (w : Bool) : ℝ := if w then 1/5 else 9/10
  change (∫ w, f w ∂μ) = _ ∧ (∫ w, min (f w) (f (!w)) ∂μ) = _ ∧ (∫ z, min (f z.1) (f z.2) ∂μ.prod μ) = _ ∧ _
  constructor
  · norm_num [μ,f,h,integral_bernoulliMeasure,smul_eq_mul]
  constructor
  · norm_num [μ,f,h,integral_bernoulliMeasure,smul_eq_mul]
  constructor
  · have m : Measurable (fun z : Bool × Bool => min (f z.1) (f z.2)) := measurable_of_finite _
    have hi : Integrable (fun z : Bool × Bool => min (f z.1) (f z.2)) (μ.prod μ) := by
      apply Integrable.of_bound m.aestronglyMeasurable 1
      filter_upwards with z
      rcases z with ⟨x,y⟩; cases x <;> cases y <;> norm_num [f]
    rw [integral_prod _ hi]
    norm_num [μ,f,h,integral_bernoulliMeasure,smul_eq_mul]
  · change (bernoulliMeasure true false h).map _ = _
    rw [map_bernoulliMeasure]
    ext S hS
    classical
    change bernoulliMeasure false true h S = bernoulliMeasure true false h S
    simp only [bernoulliMeasure_apply h hS]
    split_ifs <;> norm_num [h,unitInterval.toNNReal,unitInterval.symm]

/-- Conditioning the exactly-one-correct experiment on two constant
scores yields posterior correctness one half at each index. -/
theorem constant_score :
    let h : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
    let μ := bernoulliMeasure true false h
    let C (i w : Bool) : ℝ := if i = w then 1 else 0
    let I := MeasurableSpace.comap (fun _ : Bool => ((1/2:ℝ), (1/2:ℝ))) inferInstance
    (∀ i, condExp I μ (C i) = (fun _ => (1/2:ℝ))) ∧
      μ.real {w | ∃ i, C i w = 1} = 1 ∧
      (∫ w, max (condExp I μ (C true) w) (condExp I μ (C false) w) ∂μ) = 1/2 := by
  let h : unitInterval := ⟨1/2,by constructor <;> norm_num⟩
  let μ := bernoulliMeasure true false h
  let C (i w : Bool) : ℝ := if i = w then 1 else 0
  let I := MeasurableSpace.comap (fun _ : Bool => ((1/2:ℝ), (1/2:ℝ))) inferInstance
  have : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have field : I = ⊥ := MeasurableSpace.comap_const _
  have c (i : Bool) : condExp I μ (C i) = (fun _ => (1/2:ℝ)) := by
    rw [field,condExp_bot]
    cases i <;> norm_num [μ,h,C,integral_bernoulliMeasure,smul_eq_mul]
  refine ⟨c,?_,?_⟩
  · change μ.real {w | ∃ i, C i w = 1} = 1
    rw [show {w | ∃ i, C i w = 1} = Set.univ from Set.eq_univ_of_forall fun w => ⟨w,by simp [C]⟩,probReal_univ]
  · change (∫ w, max (condExp I μ (C true) w) (condExp I μ (C false) w) ∂μ) = 1/2
    rw [c,c]
    simp only [max_self,integral_const,probReal_univ,one_smul]


/-- For equal per-chain marginal path laws, the finite-horizon sum of
all downcrossing probabilities reduces to K times its puzzle mean. -/
theorem iid_population_flux {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (π : Measure X) [IsProbabilityMeasure π] (κ : Kernel X Ω) [IsMarkovKernel κ]
    {k T : ℕ} (hT : 1 ≤ T) (paths : Fin (k+1) → Ω → Coverage.Path) (hm : ∀ i, Measurable (paths i))
    (same : ∀ i s, ∀ᵐ x ∂π, (κ x).real (paths i ⁻¹' Coverage.down s) = (κ x).real (paths 0 ⁻¹' Coverage.down s)) :
    (κ ∘ₘ π).real (Coverage.covered paths (Coverage.ever T)) -
      (κ ∘ₘ π).real (Coverage.covered paths (Coverage.rightAt T)) ≤
      min 1 ((k+1:ℝ) * ∫ x, ∑ s ∈ Finset.Ico 1 T, (κ x).real (paths 0 ⁻¹' Coverage.down s) ∂π) := by
  have hd (i : Fin (k+1)) (s : ℕ) : MeasurableSet (paths i ⁻¹' Coverage.down s) :=
    hm i ((Coverage.rightAt_meas s).diff (Coverage.rightAt_meas (s+1)))
  have eq (i : Fin (k+1)) (s : ℕ) :
      (κ ∘ₘ π).real (paths i ⁻¹' Coverage.down s) = ∫ x, (κ x).real (paths 0 ⁻¹' Coverage.down s) ∂π :=
    (Coverage.mixture_event π κ _ (hd i s)).trans (integral_congr_ae (same i s))
  have h := Coverage.flux_downcrossing_bound (κ ∘ₘ π) paths hm hT
  simp_rw [eq] at h
  rw [integral_finsetSum]
  · simpa using h
  · intro s _
    apply Integrable.of_bound (κ.measurable_coe (hd 0 s) |>.ennreal_toReal |>.aestronglyMeasurable) 1
    filter_upwards with x
    exact Real.norm_of_nonneg measureReal_nonneg ▸ measureReal_le_one

/-- The two deterministic paths in Appendix B each start correct and only
the first subsequently fails. The common-law power surrogate disagrees
with their true ever/final pool deficit. -/
theorem heterogeneous_pair :
    let paths (i : Fin 2) (_ : Unit) (t : ℕ) := decide (i = 1 ∨ t = 1)
    let μ : Measure Unit := Measure.dirac ()
    μ.real (Coverage.covered paths (Coverage.ever 2)) - μ.real (Coverage.covered paths (Coverage.rightAt 2)) = 0 ∧
    (μ.real (paths 0 ⁻¹' (Coverage.ever 2)ᶜ) + μ.real (paths 0 ⁻¹' (Coverage.ever 2 \ Coverage.rightAt 2)))^2 -
        (μ.real (paths 0 ⁻¹' (Coverage.ever 2)ᶜ))^2 = 1 := by
  let paths (i : Fin 2) (_ : Unit) (t : ℕ) := decide (i = 1 ∨ t = 1)
  have e (w : Unit) : paths 0 w ∈ Coverage.ever 2 := Set.mem_iUnion.mpr ⟨1,Set.mem_iUnion.mpr ⟨by decide,by norm_num [paths,Coverage.rightAt]⟩⟩
  have f (w : Unit) : paths 1 w ∈ Coverage.rightAt 2 := by norm_num [paths,Coverage.rightAt]
  have cf : Coverage.covered paths (Coverage.rightAt 2) = Set.univ :=
    Set.eq_univ_of_forall fun w => Set.mem_iUnion.mpr ⟨1,f w⟩
  have ce : Coverage.covered paths (Coverage.ever 2) = Set.univ :=
    Set.eq_univ_of_forall fun w => Set.mem_iUnion.mpr ⟨0,e w⟩
  have no : paths 0 ⁻¹' (Coverage.ever 2)ᶜ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun w h => h (e w)
  have miss : paths 0 ⁻¹' (Coverage.ever 2 \ Coverage.rightAt 2) = Set.univ :=
    Set.eq_univ_of_forall fun w => ⟨e w,by norm_num [paths,Coverage.rightAt]⟩
  change (Measure.dirac ()).real (Coverage.covered paths (Coverage.ever 2)) -
    (Measure.dirac ()).real (Coverage.covered paths (Coverage.rightAt 2)) = 0 ∧
    ((Measure.dirac ()).real (paths 0 ⁻¹' (Coverage.ever 2)ᶜ) + (Measure.dirac ()).real (paths 0 ⁻¹' (Coverage.ever 2 \ Coverage.rightAt 2)))^2 -
    ((Measure.dirac ()).real (paths 0 ⁻¹' (Coverage.ever 2)ᶜ))^2 = 1
  rw [ce,cf,no,miss]
  norm_num

end CoRe.PoolRisk
