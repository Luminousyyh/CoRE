import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Tactic

/-! Pool probabilities on arbitrary path spaces, heterogeneous flux correction,
and the depth–breadth exchange calculation. -/

open Set MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped BigOperators ENNReal Topology

noncomputable section
namespace CoRe.Coverage

variable {Ω A X : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace X]

/-- At least one path belongs to the specified success event. -/
def covered {K : ℕ} (paths : Fin K → Ω → A) (event : Set A) : Set Ω :=
  ⋃ i, paths i ⁻¹' event

theorem measurable_covered {K : ℕ} (paths : Fin K → Ω → A) (hm : ∀ i, Measurable (paths i))
    {E : Set A} (hE : MeasurableSet E) : MeasurableSet (covered paths E) :=
  MeasurableSet.iUnion fun i ↦ hm i hE

omit [MeasurableSpace Ω] [MeasurableSpace A] in
theorem covered_mono {K : ℕ} (paths : Fin K → Ω → A) {F E : Set A} (h : F ⊆ E) :
    covered paths F ⊆ covered paths E := iUnion_mono fun _ ↦ preimage_mono h

/-- Conditional law at one puzzle; independence concerns the entire chain paths. -/
theorem failure_product {K : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (paths : Fin K → Ω → A) (hm : ∀ i, Measurable (paths i)) (ind : iIndepFun paths μ)
    (F : Set A) (hF : MeasurableSet F) :
    1 - μ.real (covered paths F) = ∏ i, μ.real (paths i ⁻¹' Fᶜ) := by
  rw [← probReal_compl_eq_one_sub (measurable_covered paths hm hF)]
  have fact := ind.measure_inter_preimage_eq_mul (Finset.univ : Finset (Fin K))
    (sets := fun _ ↦ Fᶜ) (fun _ _ ↦ hF.compl)
  have hr := congrArg ENNReal.toReal fact
  simpa [covered, Set.compl_iUnion, measureReal_def, ENNReal.toReal_prod] using hr

theorem failure_power {K : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (paths : Fin K → Ω → A) (hm : ∀ i, Measurable (paths i)) (ind : iIndepFun paths μ)
    (F : Set A) (hF : MeasurableSet F) (p : ℝ) (same : ∀ i, μ.real (paths i ⁻¹' F) = p) :
    1 - μ.real (covered paths F) = (1-p)^K := by
  rw [failure_product μ paths hm ind F hF]
  have one (i : Fin K) : μ.real (paths i ⁻¹' Fᶜ) = 1-p := by
    rw [preimage_compl, probReal_compl_eq_one_sub (hm i hF), same i]
  simp only [one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The law of total probability for an arbitrary distribution of puzzles and path kernel. -/
theorem mixture_event (π : Measure X) (κ : Kernel X Ω) [IsMarkovKernel κ]
    (F : Set Ω) (hF : MeasurableSet F) :
    (κ ∘ₘ π).real F = ∫ x, (κ x).real F ∂π := by
  rw [measureReal_def, Measure.bind_apply hF κ.aemeasurable]
  exact (integral_toReal (κ.measurable_coe hF).aemeasurable
    (ae_of_all π (fun x ↦ measure_lt_top (κ x) F))).symm

theorem integrable_kernel_prob (π : Measure X) [IsFiniteMeasure π] (κ : Kernel X Ω)
    [IsMarkovKernel κ] {F : Set Ω} (hF : MeasurableSet F) :
    Integrable (fun x ↦ (κ x).real F) π :=
  Integrable.of_bound (κ.measurable_coe hF).ennreal_toReal.aestronglyMeasurable 1
    (ae_of_all π fun x ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      using (measureReal_le_one : (κ x).real F ≤ 1))

theorem reliability_and_coverage {K : ℕ} (i₀ : Fin K) (π : Measure X) [IsProbabilityMeasure π]
    (κ : Kernel X Ω) [IsMarkovKernel κ] (paths : Fin K → Ω → A) (hm : ∀ i, Measurable (paths i))
    (ind : ∀ᵐ x ∂π, iIndepFun paths (κ x)) (F : Set A) (hF : MeasurableSet F)
    (p : X → ℝ) (same : ∀ᵐ x ∂π, ∀ i, (κ x).real (paths i ⁻¹' F) = p x) :
    (κ ∘ₘ π).real (paths i₀ ⁻¹' F) = ∫ x, p x ∂π ∧
      1 - (κ ∘ₘ π).real (covered paths F) = ∫ x, (1-p x)^K ∂π := by
  constructor
  · rw [mixture_event π κ _ (hm i₀ hF)]
    exact integral_congr_ae (same.mono fun _ h ↦ h i₀)
  · rw [mixture_event π κ _ (measurable_covered paths hm hF)]
    have h1 : (∫ _ : X, (1 : ℝ) ∂π) = 1 := by simp
    rw [← h1, ← integral_sub (integrable_const _) (integrable_kernel_prob π κ (measurable_covered paths hm hF))]
    apply integral_congr_ae
    filter_upwards [ind, same] with x hi hs
    simpa [h1] using failure_power (κ x) paths hm hi F hF (p x) hs

theorem one_chain_flux (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → A)
    (hm : Measurable f) {F E : Set A} (hF : MeasurableSet F) (hE : MeasurableSet E)
    (sub : F ⊆ E) :
    μ.real (f ⁻¹' Fᶜ) = μ.real (f ⁻¹' Eᶜ) + μ.real (f ⁻¹' (E \ F)) := by
  have eq : f ⁻¹' Fᶜ = (f ⁻¹' Eᶜ) ∪ (f ⁻¹' (E \ F)) := by
    ext w
    change f w ∉ F ↔ f w ∉ E ∨ (f w ∈ E ∧ f w ∉ F)
    tauto_set
  rw [eq, measureReal_union]
  · exact disjoint_left.mpr fun _ h h' ↦ h h'.1
  · exact hm (hE.diff hF)

/-- The products specialize to powers only after equality of the corresponding
one-chain marginals is imposed. `E` is ever-correct and `F` final-correct. -/
theorem flux_heterogeneous {K : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (paths : Fin K → Ω → A) (hm : ∀ i, Measurable (paths i)) (ind : iIndepFun paths μ)
    {E F : Set A} (hE : MeasurableSet E) (hF : MeasurableSet F) (sub : F ⊆ E) :
    μ.real (covered paths E) - μ.real (covered paths F) =
      (∏ i, (μ.real (paths i ⁻¹' Eᶜ) + μ.real (paths i ⁻¹' (E \ F)))) -
      ∏ i, μ.real (paths i ⁻¹' Eᶜ) := by
  have a := failure_product μ paths hm ind F hF
  have b := failure_product μ paths hm ind E hE
  simp_rw [one_chain_flux μ _ (hm _) hF hE sub] at a
  linarith

theorem flux_mixture {K : ℕ} (π : Measure X) [IsProbabilityMeasure π]
    (κ : Kernel X Ω) [IsMarkovKernel κ] (paths : Fin K → Ω → A)
    (hm : ∀ i, Measurable (paths i)) (ind : ∀ᵐ x ∂π, iIndepFun paths (κ x))
    {E F : Set A} (hE : MeasurableSet E) (hF : MeasurableSet F) (sub : F ⊆ E) :
    (κ ∘ₘ π).real (covered paths E) - (κ ∘ₘ π).real (covered paths F) =
      ∫ x, ((∏ i, ((κ x).real (paths i ⁻¹' Eᶜ) + (κ x).real (paths i ⁻¹' (E \ F)))) -
        ∏ i, (κ x).real (paths i ⁻¹' Eᶜ)) ∂π := by
  rw [mixture_event π κ _ (measurable_covered paths hm hE),
    mixture_event π κ _ (measurable_covered paths hm hF),
    ← integral_sub (integrable_kernel_prob π κ (measurable_covered paths hm hE))
      (integrable_kernel_prob π κ (measurable_covered paths hm hF))]
  exact integral_congr_ae <| ind.mono fun x h ↦ flux_heterogeneous (κ x) paths hm h hE hF sub

theorem flux_iid {K : ℕ} (π : Measure X) [IsProbabilityMeasure π]
    (κ : Kernel X Ω) [IsMarkovKernel κ] (paths : Fin K → Ω → A)
    (hm : ∀ i, Measurable (paths i)) (ind : ∀ᵐ x ∂π, iIndepFun paths (κ x))
    {E F : Set A} (hE : MeasurableSet E) (hF : MeasurableSet F) (sub : F ⊆ E)
    (h r : X → ℝ) (hh : ∀ᵐ x ∂π, ∀ i, (κ x).real (paths i ⁻¹' Eᶜ) = h x)
    (hr : ∀ᵐ x ∂π, ∀ i, (κ x).real (paths i ⁻¹' (E \ F)) = r x) :
    (κ ∘ₘ π).real (covered paths E) - (κ ∘ₘ π).real (covered paths F) =
      ∫ x, ((h x + r x)^K - (h x)^K) ∂π := by
  rw [flux_mixture π κ paths hm ind hE hF sub]
  apply integral_congr_ae
  filter_upwards [hh, hr] with x h₁ h₂
  simp only [h₁, h₂, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem flux_bounds {K : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (paths : Fin K → Ω → A) (hm : ∀ i, Measurable (paths i)) {E F : Set A}
    (hF : MeasurableSet F) (sub : F ⊆ E) :
    0 ≤ μ.real (covered paths E) - μ.real (covered paths F) ∧
    μ.real (covered paths E) - μ.real (covered paths F) ≤
      min 1 (∑ i, μ.real (paths i ⁻¹' (E \ F))) := by
  have hsub := covered_mono paths sub
  constructor
  · exact sub_nonneg.mpr (measureReal_mono hsub)
  · refine le_min ?_ ?_
    · linarith [show μ.real (covered paths E) ≤ 1 from measureReal_le_one,
        show 0 ≤ μ.real (covered paths F) from measureReal_nonneg]
    · rw [← measureReal_sdiff hsub (measurable_covered paths hm hF)]
      apply le_trans (measureReal_mono (s₂ := covered paths (E \ F)) ?_)
        (measureReal_iUnion_fintype_le _)
      rintro w ⟨hw, hnot⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp hw
      exact mem_iUnion.mpr ⟨i, hi, fun hf ↦ hnot (mem_iUnion.mpr ⟨i, hf⟩)⟩

/-- The path space is given the product sigma-field. -/
abbrev Path := ℕ → Bool

def rightAt (t : ℕ) : Set Path := {w | w t = true}
def ever (T : ℕ) : Set Path := ⋃ t ∈ Finset.Icc 1 T, rightAt t
def down (t : ℕ) : Set Path := rightAt t \ rightAt (t+1)

theorem rightAt_meas (t : ℕ) : MeasurableSet (rightAt t) := by
  change MeasurableSet ((fun w : Path ↦ w t) ⁻¹' ({true} : Set Bool))
  exact (measurable_pi_apply t) (measurableSet_singleton true)

theorem ever_meas (T : ℕ) : MeasurableSet (ever T) :=
  MeasurableSet.iUnion fun t ↦ MeasurableSet.iUnion fun _ ↦ rightAt_meas t

theorem rightAt_sub_ever {T : ℕ} (hT : 1 ≤ T) : rightAt T ⊆ ever T :=
  fun _ hw ↦ mem_iUnion.mpr ⟨T, mem_iUnion.mpr ⟨Finset.mem_Icc.mpr ⟨hT, le_rfl⟩, hw⟩⟩

/-- A correct observation followed by a wrong endpoint has a consecutive downcrossing. -/
theorem lost_subset_down (T : ℕ) : ever T \ rightAt T ⊆ ⋃ s ∈ Finset.Ico 1 T, down s := by
  rintro w ⟨hw, hT⟩
  obtain ⟨t, ht⟩ := mem_iUnion.mp hw
  obtain ⟨ht, hc⟩ := mem_iUnion.mp ht
  obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
  have ex : ∃ k, t ≤ k ∧ k ≤ T ∧ w k ≠ true := ⟨T, htT, le_rfl, hT⟩
  classical
  let k := Nat.find ex
  obtain ⟨hkt, hkT, hkw⟩ := Nat.find_spec ex
  change t ≤ k at hkt
  change k ≤ T at hkT
  change w k ≠ true at hkw
  change w t = true at hc
  have htc : t < k := lt_of_le_of_ne hkt (fun he ↦ hkw (he ▸ hc))
  have prev : w (k-1) = true := by
    by_contra h
    exact Nat.find_min ex (show k-1 < k by omega) ⟨by omega, by omega, h⟩
  refine mem_iUnion.mpr ⟨k-1, mem_iUnion.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, prev, ?_⟩⟩
  change w (k-1+1) ≠ true
  rw [show k-1+1 = k by omega]
  exact hkw

/-- This bound uses no independence, and permits a different downcrossing law at each chain. -/
theorem flux_downcrossing_bound {K : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (paths : Fin K → Ω → Path) (hm : ∀ i, Measurable (paths i)) {T : ℕ} (hT : 1 ≤ T) :
    μ.real (covered paths (ever T)) - μ.real (covered paths (rightAt T)) ≤
      min 1 (∑ i, ∑ s ∈ Finset.Ico 1 T, μ.real (paths i ⁻¹' down s)) := by
  refine (flux_bounds μ paths hm (rightAt_meas T) (rightAt_sub_ever hT)).2.trans (min_le_min_left _ ?_)
  apply Finset.sum_le_sum
  intro i _
  refine (measureReal_mono (preimage_mono (f := paths i) (lost_subset_down T))).trans ?_
  simp_rw [preimage_iUnion]
  exact measureReal_biUnion_finset_le _ _

/-- Sharp per-puzzle absolute difference from a reference restart accuracy. -/
theorem absolute_restart_cap (a : ℝ) (ha : a ∈ Set.Icc 0 1) :
    (∀ b ∈ Set.Icc (0:ℝ) 1, |b-a| ≤ max a (1-a)) ∧
    (∃ b ∈ Set.Icc (0:ℝ) 1, |b-a| = max a (1-a)) ∧
    (a=0 ∨ a=1 → max a (1-a)=1) := by
  refine ⟨fun b hb => abs_le.mpr ⟨?_,?_⟩,?_,?_⟩
  · linarith [le_max_left a (1-a),hb.1]
  · linarith [le_max_right a (1-a),hb.2]
  · rcases le_total a (1-a) with h|h
    · exact ⟨1,by norm_num,by rw [max_eq_right h,abs_of_nonneg (by linarith [ha.2])]⟩
    · exact ⟨0,by norm_num,by simp [max_eq_left h,abs_of_nonneg ha.1]⟩
  · rintro (rfl|rfl) <;> norm_num

/-- A departure followed by a return at T incurs zero ever/final deficit. -/
theorem departure_then_return :
    let w : Path := fun t ↦ decide (t = 1 ∨ t = 3)
    w ∈ down 1 ∧ w ∈ ever 3 ∧ w ∈ rightAt 3 ∧ w ∉ ever 3 \ rightAt 3 := by
  dsimp only
  have h : (fun t : ℕ ↦ decide (t = 1 ∨ t = 3)) ∈ rightAt 3 := by norm_num [rightAt]
  exact ⟨by norm_num [down, rightAt], rightAt_sub_ever (by decide) h, h, fun hf ↦ hf.2 h⟩

