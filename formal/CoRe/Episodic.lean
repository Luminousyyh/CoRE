import CoRe.Occupation
import Mathlib.MeasureTheory.Integral.Pi

open MeasureTheory Finset Set
open scoped BigOperators ENNReal

noncomputable section
namespace CoRe.Episodic

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

def strata (S : Set Ω) (A : Finset ι) (i : ι) : Set Ω := if i ∈ A then S else Sᶜ

def cell (S : Set Ω) (A : Finset ι) : Set (ι → Ω) := Set.univ.pi (strata S A)

lemma measurable_cell {S : Set Ω} (hS : MeasurableSet S) (A : Finset ι) :
    MeasurableSet (cell S A) :=
  MeasurableSet.univ_pi (fun i => by by_cases h : i ∈ A <;> simp [strata,h,hS,hS.compl])

/-- Product-law mass and a selected coordinate's integral on a complete active
mask. Inactive coordinates enter through their complement probabilities. -/
theorem active_row_on_cell {S : Set Ω} (hS : MeasurableSet S) (A : Finset ι)
    {i : ι} (hi : i ∈ A) {φ : Ω → ℝ} (hm : Measurable φ) :
    (∫ x in cell S A, φ (x i) ∂Measure.pi (fun _ : ι => μ)) =
      (Measure.pi (fun _ : ι => μ)).real (cell S A) * ((∫ x in S, φ x ∂μ) / μ.real S) := by
  let F := strata S A
  have hFi : F i = S := if_pos hi
  have hmass : (Measure.pi (fun _ : ι => μ)).real (cell S A) =
      (∏ j ∈ univ.erase i, μ.real (F j)) * μ.real S := by
    calc
      _ = ∏ j, μ.real (F j) := by simp [cell, Measure.real, Measure.pi_pi, ENNReal.toReal_prod, F]
      _ = _ := by rw [← prod_erase_mul _ _ (mem_univ i), hFi]
  have heval : (∫ x in cell S A, φ (x i) ∂Measure.pi (fun _ : ι => μ)) =
      (∏ j ∈ univ.erase i, μ.real (F j)) * (∫ x in S, φ x ∂μ) := by
    rw [cell, Measure.restrict_pi_pi]
    let ν := fun j => μ.restrict (F j)
    change (∫ x, φ (Function.eval i x) ∂Measure.pi ν) = _
    rw [← integral_map (measurable_pi_apply i).aemeasurable hm.aestronglyMeasurable,
      Measure.pi_map_eval, integral_smul_measure]
    simp only [ν, Measure.restrict_apply_univ, ENNReal.toReal_prod, smul_eq_mul, Measure.real, hFi]
  rw [heval, hmass]
  by_cases hs : μ.real S = 0
  · have zero : μ S = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hs
    simp [hs,Measure.restrict_eq_zero.mpr zero]
  · field_simp

theorem active_average_on_cell {S : Set Ω} (hS : MeasurableSet S) (A : Finset ι)
    (hA : A.Nonempty) {φ : Ω → ℝ} (hm : Measurable φ) (hi : IntegrableOn φ S μ) :
    (∫ x in cell S A, (∑ i ∈ A, φ (x i)) / A.card ∂Measure.pi (fun _ : ι => μ)) =
      (Measure.pi (fun _ : ι => μ)).real (cell S A) * ((∫ x in S, φ x ∂μ) / μ.real S) := by
  rw [integral_div, integral_finsetSum]
  · simp_rw [sum_congr rfl (fun i hi => active_row_on_cell μ hS A hi hm)]
    simp [Nat.cast_ne_zero.mpr hA.card_pos.ne']
  · intro i h
    rw [cell, Measure.restrict_pi_pi]
    apply integrable_comp_eval
    simpa [strata,h,IntegrableOn] using hi

def activeRows (S : Set Ω) (x : ι → Ω) : Finset ι := by
  classical
  exact Finset.univ.filter fun i => x i ∈ S

def rowAverage (S : Set Ω) (φ : Ω → ℝ) (x : ι → Ω) : ℝ :=
  (∑ i ∈ activeRows S x, φ (x i)) / (activeRows S x).card

theorem mem_cell_iff {S : Set Ω} (A : Finset ι) (x : ι → Ω) :
    x ∈ cell S A ↔ activeRows S x = A := by
  classical
  change (∀ i ∈ (Set.univ : Set ι), x i ∈ strata S A i) ↔ _
  simp only [Set.mem_univ, forall_const]
  constructor
  · intro h
    ext i
    by_cases hi : i ∈ A <;> simpa [activeRows, strata, hi] using h i
  · intro h i
    have he : i ∈ activeRows S x ↔ i ∈ A := by rw [h]
    by_cases hi : i ∈ A <;> simpa [activeRows, strata, hi] using he

theorem active_average (S : Set Ω) (hS : MeasurableSet S)
    (φ : Ω → ℝ) (hm : Measurable φ) (hi : IntegrableOn φ S μ) :
    (∫ x, rowAverage S φ x ∂Measure.pi (fun _ : ι => μ)) =
      CoRe.Occupation.activeProbability (Fintype.card ι) (μ.real S) *
        ((∫ x in S, φ x ∂μ) / μ.real S) := by
  classical
  let ν := Measure.pi (fun _ : ι => μ)
  let C := cell (ι := ι) S
  let v := (∫ x in S, φ x ∂μ) / μ.real S
  have hd : Pairwise (Function.onFun Disjoint C) := by
    intro A B hab
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hab (((mem_cell_iff A x).mp hx).symm.trans ((mem_cell_iff B x).mp hy))
  have hU : (⋃ A, C A) = Set.univ := by
    apply Set.eq_univ_of_forall
    exact fun x => Set.mem_iUnion.mpr ⟨activeRows S x, (mem_cell_iff _ _).mpr rfl⟩
  have eq (A : Finset ι) : Set.EqOn (rowAverage S φ)
      (fun x => (∑ i ∈ A, φ (x i)) / A.card) (C A) := by
    intro x hx
    simp [rowAverage,(mem_cell_iff A x).mp hx]
  have intcell (A : Finset ι) : IntegrableOn (rowAverage S φ) (C A) ν := by
    apply (integrableOn_congr_fun (eq A) (measurable_cell hS A)).mpr
    change Integrable _ ((Measure.pi _).restrict (Set.univ.pi _))
    rw [Measure.restrict_pi_pi]
    apply Integrable.div_const
    apply integrable_finsetSum
    intro i h
    apply integrable_comp_eval
    simpa [strata,h,IntegrableOn] using hi
  have cellval (A : Finset ι) : (∫ x in C A, rowAverage S φ x ∂ν) =
      (if A = ∅ then 0 else ν.real (C A)) * v := by
    rw [setIntegral_congr_fun (measurable_cell hS A) (eq A)]
    by_cases h : A = ∅
    · simp [h]
    · rw [if_neg h]
      exact active_average_on_cell μ hS A (Finset.nonempty_iff_ne_empty.mpr h) hm hi
  have hmass : (∑ A, ν.real (C A)) = 1 := by
    rw [← measureReal_iUnion_fintype hd (fun A => measurable_cell hS A), hU, probReal_univ]
  have hempty : ν.real (C ∅) = (1 - μ.real S) ^ Fintype.card ι := by
    calc
      _ = (μ.real Sᶜ)^Fintype.card ι := by simp [ν,C,cell,strata,Measure.real,Measure.pi_pi]
      _ = _ := by rw [probReal_compl_eq_one_sub hS]
  calc
    _ = ∫ x in ⋃ A, C A, rowAverage S φ x ∂ν := by rw [hU, setIntegral_univ]
    _ = ∑ A, (if A = ∅ then 0 else ν.real (C A)) * v := by
      rw [integral_iUnion_fintype (fun A => measurable_cell hS A) hd intcell]
      exact Finset.sum_congr rfl fun A _ => cellval A
    _ = _ := by
      rw [← Finset.sum_mul]
      have split : (∑ A, (if A = ∅ then 0 else ν.real (C A))) + ν.real (C ∅) = 1 := by
        rw [← hmass]
        let f := fun A : Finset ι => ν.real (C A)
        calc
          _ = (∑ A ∈ Finset.univ.erase ∅, f A) + f ∅ := by
            congr 1
            rw [← Finset.sum_erase_add Finset.univ (fun A => if A = ∅ then 0 else f A) (a := ∅) (by simp)]
            simp only [ite_true,add_zero]
            exact Finset.sum_congr rfl fun A h => if_neg (Finset.ne_of_mem_erase h)
          _ = _ := Finset.sum_erase_add _ f (Finset.mem_univ _)
      rw [hempty] at split
      change _ = (1 - (1 - μ.real S) ^ Fintype.card ι) * v
      congr 1
      linarith

end CoRe.Episodic
