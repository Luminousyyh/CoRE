import Mathlib.Probability.UniformOn
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import CoRe.Occupation

/-! The step numbered zero here is the first processed step in the manuscript. -/
namespace CoRe.Halting

open Finset MeasureTheory

/-- At tick i+1 the independent exploration coin vetoes when its uniform minimum
exceeds i+1. There are H-1 possible minimum values. -/
def veto {F : Type*} [DivisionRing F] (ε : F) (H i : ℕ) : F :=
  ε * ((H - (i+1) : ℕ) : F) / ((H-1 : ℕ) : F)

def survival {F : Type*} [CommMonoid F] (v : ℕ → F) (i : ℕ) : F :=
  ∏ j ∈ range i, v j

theorem survival_zero {F : Type*} [CommMonoid F] (v : ℕ → F) : survival v 0 = 1 := by
  simp [survival]

theorem survival_succ {F : Type*} [CommMonoid F] (v : ℕ → F) (i : ℕ) :
    survival v (i+1) = survival v i * v i := prod_range_succ ..

theorem independent_continuation (v b : ℝ) (hv : v ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    v ≤ 1 - (1-v)*b ∧ (1-(1-v)*b = v ↔ v=1 ∨ b=1) := by
  have he : 1-(1-v)*b-v = (1-v)*(1-b) := by ring
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr hb.2)]
  · rw [← sub_eq_zero, he, mul_eq_zero]; constructor <;> rintro (h|h)
    · left; linarith
    · right; linarith
    · left; linarith
    · right; linarith

theorem product_floor {v c : ℕ → ℝ} (hv : ∀ i, 0 ≤ v i) (hc : ∀ i, v i ≤ c i) (t : ℕ) :
    survival v t ≤ survival c t :=
  prod_le_prod (fun i _ => hv i) (fun i _ => hc i)

theorem expected_length_floor {v c : ℕ → ℝ} (hv : ∀ i, 0 ≤ v i)
    (hc : ∀ i, v i ≤ c i) (H : ℕ) :
    (∑ t ∈ range H, survival v t) ≤ ∑ t ∈ range H, survival c t :=
  sum_le_sum fun t _ => product_floor hv hc t

/-- Monotone likelihood ratio of two survival sequences, including zero factors. -/
theorem cross_products {v c : ℕ → ℝ} (hv : ∀ i, 0 ≤ v i) (hc : ∀ i, v i ≤ c i)
    {i j : ℕ} (hij : i ≤ j) : survival c i * survival v j ≤ survival v i * survival c j := by
  induction j, hij using Nat.le_induction with
  | base => rw [mul_comm]
  | succ j hij ih =>
    rw [survival_succ v, survival_succ c, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul ih (hc j) (hv j) (mul_nonneg (prod_nonneg fun k _ => hv k)
      (prod_nonneg fun k _ => (hv k).trans (hc k)))

theorem normalized_floor {v c : ℕ → ℝ} (hv : ∀ i, 0 ≤ v i) (hc : ∀ i, v i ≤ c i)
    (H d : ℕ) (hH : 0 < H) :
    Occupation.tailWeight (range H) (survival v) d ≤
      Occupation.tailWeight (range H) (survival c) d := by
  have hp (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) : 0 < ∑ t ∈ range H, survival f t :=
    sum_pos' (fun t _ => prod_nonneg fun j _ => hf j)
      ⟨0, mem_range.mpr hH, by rw [survival_zero]; norm_num⟩
  exact Occupation.normalized_tail_ge _ _ _ _ (hp v hv) (hp c fun i => (hv i).trans (hc i))
    fun _ _ _ _ h₁ h₂ => cross_products hv hc (h₁.le.trans h₂)

/-- Exact calculation uses the rational instance for the same product of veto probabilities. -/
def ref16 (i : ℕ) : ℚ := survival (veto (1/10 : ℚ) 16) i

def mean16 : ℚ := ∑ i ∈ range 16, ref16 i

theorem rounded_depth_two :
    99270 / 1000000 < (mean16-1)/mean16 ∧ (mean16-1)/mean16 < 993 / 10000 := by
  decide +kernel

theorem rounded_depth_three :
    919 / 100000 < (mean16-1-ref16 1)/mean16 ∧
    (mean16-1-ref16 1)/mean16 < 93 / 10000 := by
  decide +kernel

theorem cast_ref16 (i : ℕ) : (ref16 i : ℝ) = survival (veto (1/10 : ℝ) 16) i := by
  unfold ref16 survival veto
  push_cast
  rfl

theorem cast_mean16 : (mean16 : ℝ) = ∑ i ∈ range 16, survival (veto (1/10 : ℝ) 16) i := by
  simp [mean16, cast_ref16]

/-- Counting identities for completed and in-progress slots give a bound independent
of the number of completed cycles. Inputs are realized counts along one trajectory. -/
theorem refill_edge {ι : Type*} [Fintype ι] (age : ι → ℝ) (T B U F n avg : ℝ)
    (hage : ∀ i, age i ∈ Set.Icc 0 T) (havg : avg ∈ Set.Icc 0 T)
    (hnum : (Fintype.card ι : ℝ) ≤ B) (hF : F = n + Fintype.card ι)
    (hU : B*U = n*avg + ∑ i, age i) :
    |B*U-F*avg| ≤ B*T := by
  have hdiff : B*U-F*avg = ∑ i, (age i-avg) := by
    rw [hU,hF,sum_sub_distrib]; simp; ring
  rw [hdiff]
  calc
    _ ≤ ∑ i, |age i-avg| := abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : ι, T := sum_le_sum fun i _ => abs_le.mpr ⟨by linarith [(hage i).1,havg.2], by linarith [(hage i).2,havg.1]⟩
    _ ≤ B*T := by simpa using mul_le_mul_of_nonneg_right hnum (havg.1.trans havg.2)

theorem episodic_edge (T B U F n avg r : ℝ) (hB : 0 ≤ B) (hr : r ∈ Set.Icc 0 T)
    (ha : avg ∈ Set.Icc 0 T) (hU : U=n*avg+r) (hF : F=B*(n+if 0<r then 1 else 0)) :
    |B*U-F*avg| ≤ B*T := by
  rcases lt_or_ge 0 r with h|h
  · rw [hU,hF,if_pos h, show B*(n*avg+r)-B*(n+1)*avg=B*(r-avg) by ring, abs_mul, abs_of_nonneg hB]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [ha.2,hr.1], by linarith [hr.2,ha.1]⟩) hB
  · have : r=0 := le_antisymm h hr.1
    subst r
    rw [hU,hF]; simp [mul_assoc, mul_nonneg hB (ha.1.trans ha.2)]

noncomputable section

open Set ProbabilityTheory

def logitLoss (q : ℝ) (correct : Bool) : ℝ :=
  Real.log (1 + Real.exp (if correct then -q else q))

theorem logitLoss_nonneg (q : ℝ) (c : Bool) : 0 ≤ logitLoss q c :=
  Real.log_nonneg (by linarith [Real.exp_pos (if c then -q else q)])

theorem missed_correct_loss {q : ℝ} (hq : q ≤ 0) : Real.log 2 ≤ logitLoss q true := by
  apply Real.log_le_log (by norm_num)
  simp only [Bool.true_eq, ↓reduceIte]
  linarith [Real.one_le_exp_iff.mpr (neg_nonneg.mpr hq)]

/-- Real marginal of the fresh uniform threshold, including endpoints. -/
theorem minimum_above {H t : ℕ} (ht : 1 ≤ t) (htH : t < H) :
    (uniformOn ((Icc 2 H : Finset ℕ) : Set ℕ)).real ((Icc (t+1) H : Finset ℕ) : Set ℕ) =
      ((H-t : ℕ) : ℝ) / ((H-1 : ℕ) : ℝ) := by
  have hsub : Finset.Icc (t+1) H ⊆ Finset.Icc 2 H := Finset.Icc_subset_Icc (by omega) le_rfl
  simp only [measureReal_def,uniformOn_apply_finset,Finset.inter_eq_right.mpr hsub,Nat.card_Icc,
    ENNReal.toReal_div,ENNReal.toReal_natCast]
  rw [show H+1-(t+1)=H-t by omega, show H+1-2=H-1 by omega]

theorem floor_equality {v c : ℕ → ℝ} (H d : ℕ) (hd : 0 < d) (hdH : d < H)
    (hv : ∀ i, 0 ≤ v i) (hc : ∀ i, v i ≤ c i) (hp : ∀ i, i+1 < H → 0 < v i)
    (he : Occupation.tailWeight (range H) (survival v) d =
      Occupation.tailWeight (range H) (survival c) d) :
    ∀ i, i+1 < H → c i = v i := by
  have hH := hd.trans hdH
  have positive (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) : 0 < ∑ t ∈ range H, survival f t :=
    sum_pos' (fun t _ => prod_nonneg fun j _ => hf j)
      ⟨0,mem_range.mpr hH,by rw [survival_zero]; norm_num⟩
  have cut := Occupation.equality_on_cut (range H) (survival v) (survival c) d
    (positive v hv) (positive c fun i => (hv i).trans (hc i))
    (fun _ _ _ _ h₁ h₂ => cross_products hv hc (h₁.le.trans h₂)) he
  have pos (i : ℕ) (hi : i < H) : 0 < survival v i :=
    prod_pos fun j hj => hp j (by have := mem_range.mp hj; omega)
  have upper (j : ℕ) (hj : j < H) (hj' : d ≤ j) : survival c j = survival v j := by
    simpa only [survival_zero,one_mul] using (cut 0 (mem_range.mpr hH) j (mem_range.mpr hj) hd hj').symm
  have allEq (j : ℕ) (hj : j < H) : survival c j = survival v j := by
    rcases lt_or_ge j d with h|h
    · have e := cut j (mem_range.mpr hj) d (mem_range.mpr hdH) h le_rfl
      rw [upper d hdH le_rfl] at e
      exact mul_right_cancel₀ (pos d hdH).ne' e
    · exact upper j hj h
  intro i hi
  have e := allEq (i+1) hi
  rw [survival_succ,survival_succ,allEq i (by omega)] at e
  exact mul_left_cancel₀ (pos i (by omega)).ne' e

theorem equality_forces_base_halt {v c b : ℕ → ℝ} (H d : ℕ) (hd : 0 < d) (hdH : d < H)
    (hv : ∀ i, v i ∈ Set.Icc 0 1) (hb : ∀ i, b i ∈ Set.Icc 0 1)
    (hstrict : ∀ i, i+1 < H → v i ∈ Set.Ioo 0 1) (hbase : ∀ i, c i=1-(1-v i)*b i)
    (he : Occupation.tailWeight (range H) (survival v) d =
      Occupation.tailWeight (range H) (survival c) d) :
    ∀ i, i+1 < H → b i=1 := by
  have hfloor := floor_equality H d hd hdH (fun i => (hv i).1)
    (fun i => hbase i ▸ (independent_continuation _ _ (hv i) (hb i)).1)
    (fun i hi => (hstrict i hi).1) he
  intro i hi
  have h := hfloor i hi
  rw [hbase, (independent_continuation _ _ (hv i) (hb i)).2] at h
  exact h.resolve_left (hstrict i hi).2.ne

section ConditionalLaw
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
  (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The law μ is the reached-row law. The selected branch can depend arbitrarily
on the losses, logits and labels. -/
theorem winner_miss_bound (q : ι → Ω → ℝ) (C : ι → Ω → Bool) (J : Ω → ι)
    (hi : ∀ i, Integrable (fun w => logitLoss (q i w) (C i w)) μ)
    (hmiss : MeasurableSet {w | C (J w) w = true ∧ q (J w) w ≤ 0}) :
    μ.real {w | C (J w) w = true ∧ q (J w) w ≤ 0} ≤
      (∫ w, ∑ i, logitLoss (q i w) (C i w) ∂μ) / Real.log 2 := by
  let A := {w | C (J w) w = true ∧ q (J w) w ≤ 0}
  apply (le_div_iff₀ (Real.log_pos (by norm_num))).mpr
  calc
    _ = ∫ w, A.indicator (fun _ => Real.log 2) w ∂μ := by
      rw [integral_indicator_const _ hmiss]; rfl
    _ ≤ _ := by
      apply integral_mono ((integrable_const _).indicator hmiss) (integrable_finsetSum _ fun i _ => hi i)
      intro w
      by_cases hw : w ∈ A
      · rw [Set.indicator_of_mem hw]
        have he : C (J w) w = true ∧ q (J w) w ≤ 0 := hw
        refine le_trans ?_ (Finset.single_le_sum (f := fun i => logitLoss (q i w) (C i w))
          (fun i _ => logitLoss_nonneg _ _) (mem_univ (J w)))
        rw [he.1]; exact missed_correct_loss he.2
      · rw [Set.indicator_of_notMem hw]
        exact sum_nonneg fun i _ => logitLoss_nonneg _ _

theorem independent_halt_bound (right positive vetoed : Set Ω)
    (hv : MeasurableSet vetoed) (hi : IndepSet positive vetoedᶜ μ) (loss : ℝ)
    (hm : μ.real (right \ positive) ≤ loss) :
    (1-μ.real vetoed) * max (μ.real right-loss) 0 ≤ μ.real (positive ∩ vetoedᶜ) := by
  have inc : right ⊆ positive ∪ (right \ positive) := by
    intro x hx
    by_cases h : x ∈ positive
    · exact Or.inl h
    · exact Or.inr ⟨hx,h⟩
  have h₁ := (measureReal_mono (μ := μ) inc).trans (measureReal_union_le _ _)
  have h₂ : max (μ.real right-loss) 0 ≤ μ.real positive :=
    max_le (by linarith) measureReal_nonneg
  have hf := congrArg ENNReal.toReal hi.measure_inter_eq_mul
  change μ.real (positive ∩ vetoedᶜ) = _ at hf
  rw [ENNReal.toReal_mul] at hf
  change _ = μ.real positive * μ.real vetoedᶜ at hf
  rw [hf, probReal_compl_eq_one_sub hv, mul_comm (μ.real positive)]
  exact mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr measureReal_le_one)

theorem integral_mean_logits (q : ι → Ω → ℝ) (C : ι → Ω → Bool) [Nonempty ι] :
    (Fintype.card ι : ℝ) * (∫ w, (∑ i, logitLoss (q i w) (C i w)) / Fintype.card ι ∂μ) =
    ∫ w, ∑ i, logitLoss (q i w) (C i w) ∂μ := by
  rw [integral_div]
  field_simp [(Nat.cast_pos.mpr Fintype.card_pos : 0 < (Fintype.card ι : ℝ)).ne']

end ConditionalLaw

/-- Multiplication then summation of the reached-step continuation upper bounds. -/
theorem expected_length_upper {c haltBound : ℕ → ℝ} (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i, haltBound i ≤ 1-c i) (H : ℕ) :
    (∑ i ∈ range H, survival c i) ≤ ∑ i ∈ range H, survival (fun i => 1-haltBound i) i :=
  expected_length_floor hc (fun i => by linarith [h i]) H

theorem first_loss_bound {w b : ℕ → ℝ} {H : ℕ} (hH : 0 < H) {ET : ℝ} (he : 0 < ET)
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i) (h0 : w 0 = 1/ET) :
    b 0 ≤ ET * ∑ i ∈ range H, w i * b i := by
  have h := single_le_sum (f := fun i => w i * b i)
    (fun i _ => mul_nonneg (hw i) (hb i)) (mem_range.mpr hH)
  rw [h0, one_div_mul_eq_div] at h
  simpa [mul_comm ET] using (div_le_iff₀ he).mp h

end
end CoRe.Halting
