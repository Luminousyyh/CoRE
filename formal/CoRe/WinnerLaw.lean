import CoRe.WTA
import Mathlib.Probability.CDF
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
open MeasureTheory Set Finset Filter ProbabilityTheory
open scoped Topology ENNReal

namespace CoRe.WinnerLaw
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Strict-winner cell for one candidate, indexed by the remaining K−1
coordinates. With K=1 the comparison set is empty. -/
def cell {n : ℕ} (L : Ω → ℝ) (i : Fin (n+1)) : Set (Fin (n+1) → Ω) :=
  {v | ∀ j : Fin n, L (v i) < L (v (i.succAbove j))}

theorem measurable_cell {n : ℕ} (L : Ω → ℝ) (hm : Measurable L) (i : Fin (n+1)) :
    MeasurableSet (cell L i) := by
  have eq : cell L i = ⋂ j : Fin n, {v | L (v i) < L (v (i.succAbove j))} := by ext v; simp [cell]
  rw [eq]
  exact MeasurableSet.iInter (fun j => measurableSet_lt (hm.comp (measurable_pi_apply i)) (hm.comp (measurable_pi_apply (i.succAbove j))))

theorem cell_integral {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (L g : Ω → ℝ) (hm : Measurable L) (hg : Measurable g) (hi : Integrable g μ) (i : Fin (n+1)) :
    (∫ v in cell L i, g (v i) ∂WTA.iidLaw μ (n+1)) = ∫ w, g w * (WTA.survival μ L (L w))^n ∂μ := by
  let E := {z : Ω × (Fin n → Ω) | ∀ j, L z.1 < L (z.2 j)}
  have hE : MeasurableSet E := by
    have eq : E = ⋂ j : Fin n, {z : Ω × (Fin n → Ω) | L z.1 < L (z.2 j)} := by ext z; simp [E]
    rw [eq]
    exact MeasurableSet.iInter (fun j => measurableSet_lt (hm.comp measurable_fst) (hm.comp ((measurable_pi_apply j).comp measurable_snd)))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => Ω) i
  let ν := WTA.iidLaw μ n
  let f (z : Ω × (Fin n → Ω)) := E.indicator (fun z => g z.1) z
  have mp : MeasurePreserving e (WTA.iidLaw μ (n+1)) (μ.prod ν) := measurePreserving_piFinSuccAbove (fun _ => μ) i
  have integr : Integrable f (μ.prod ν) := (hi.comp_fst ν).indicator hE
  rw [←integral_indicator (measurable_cell L hm i)]
  calc
    _ = ∫ v, f (e v) ∂WTA.iidLaw μ (n+1) := by
      apply integral_congr_ae
      filter_upwards with v
      rfl
    _ = ∫ z, f z ∂μ.prod ν := mp.integral_comp' _
    _ = ∫ w, ∫ v, f (w,v) ∂ν ∂μ := integral_prod _ integr
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with w
      let S := {z | L w < L z}
      have eq (v : Fin n → Ω) : f (w,v) = (Set.univ.pi (fun _ => S)).indicator (fun _ => g w) v := by
        classical
        simp [f,E,S,Set.indicator,Set.mem_univ_pi]
      simp_rw [eq]
      rw [integral_indicator_const _ (MeasurableSet.univ_pi (fun _ => measurableSet_lt measurable_const hm))]
      simp [ν, WTA.iidLaw, S, WTA.survival,Measure.real,Measure.pi_pi,smul_eq_mul,mul_comm]

/-- For a measurable winner selecting the strict minimum almost surely, its
noise-path pushforward has the claimed density relative to the original
path law. It applies to the singleton pool without an atomlessness premise. -/
theorem winner_integral {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Ω → ℝ)
    (hm : Measurable L) (J : (Fin (n+1) → Ω) → Fin (n+1)) (hJ : Measurable J)
    (minimum : ∀ᵐ v ∂WTA.iidLaw μ (n+1), v ∈ cell L (J v))
    (g : Ω → ℝ) (hg : Measurable g) (hi : Integrable g μ) :
    (∫ v, g (v (J v)) ∂WTA.iidLaw μ (n+1)) =
      (n+1:ℝ) * ∫ w, g w * (1-WTA.distribution μ L (L w))^n ∂μ := by
  classical
  let f (i : Fin (n+1)) := (cell L i).indicator (fun v => g (v i))
  have hfi (i : Fin (n+1)) : Integrable (f i) (WTA.iidLaw μ (n+1)) :=
    (integrable_comp_eval (μ := fun _ : Fin (n+1) => μ) (i := i) hi).indicator (measurable_cell L hm i)
  have val : ∀ᵐ v ∂WTA.iidLaw μ (n+1), (∑ i, f i v) = g (v (J v)) := by
    filter_upwards [minimum] with v hv
    rw [sum_eq_single (J v)]
    · exact Set.indicator_of_mem hv _
    · intro i _ hh
      apply Set.indicator_of_notMem
      intro h
      obtain ⟨j,ej⟩ := Fin.exists_succAbove_eq hh
      obtain ⟨k,ek⟩ := Fin.exists_succAbove_eq hh.symm
      have a := hv j
      have b := h k
      rw [ej] at a
      rw [ek] at b
      exact lt_asymm a b
    · simp
  rw [←integral_congr_ae val,integral_finsetSum _ (fun i _ => hfi i)]
  have v (i : Fin (n+1)) : (∫ x, f i x ∂WTA.iidLaw μ (n+1)) =
      ∫ w, g w * (1-WTA.distribution μ L (L w))^n ∂μ := by
    rw [show f i = _ from rfl,integral_indicator (measurable_cell L hm i),cell_integral μ L g hm hg hi i]
    simp_rw [WTA.survival_eq_one_sub μ L hm]
  simp_rw [v]
  simp

/-- Tie-free iid pools of size at least two force the marginal loss to
have no atoms. This is not needed for a singleton pool. -/
theorem no_atoms_of_distinct {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Ω → ℝ)
    (hm : Measurable L) (hd : ∀ᵐ v ∂WTA.iidLaw μ (n+2), Function.Injective (fun i => L (v i))) :
    NullSingletonClass (μ.map L) := by
  constructor
  intro x
  let S := L ⁻¹' {x}
  have mS : MeasurableSet S := hm (measurableSet_singleton _)
  rw [Measure.map_apply hm (measurableSet_singleton _)]
  change μ S = 0
  let P := WTA.iidLaw μ (n+2)
  let R := Set.univ.pi (fun _ : Fin (n+2) => S)
  have null : P R = 0 := by
    apply compl_mem_ae_iff.mp
    filter_upwards [hd] with v hv mem
    have q (i : Fin (n+2)) : L (v i) = x := mem i (Set.mem_univ _)
    have eq : (0 : Fin (n+2)) = 1 := hv ((q 0).trans (q 1).symm)
    exact Fin.zero_ne_one eq
  simp only [P,R,WTA.iidLaw,Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at null
  by_contra hn
  exact (pow_ne_zero _ hn) null

/-- A minimum selector may use any measurable tie rule. Only the a.s.
distinctness premise is used to replace it by a strict winner. -/
theorem winner_density {n : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Ω → ℝ)
    (hm : Measurable L) (J : (Fin (n+1) → Ω) → Fin (n+1)) (hJ : Measurable J)
    (hmin : ∀ᵐ v ∂WTA.iidLaw μ (n+1), ∀ i, L (v (J v)) ≤ L (v i))
    (hd : ∀ᵐ v ∂WTA.iidLaw μ (n+1), Function.Injective (fun i => L (v i))) :
    (WTA.iidLaw μ (n+1)).map (fun v => v (J v)) = μ.withDensity
      (fun w => ENNReal.ofReal ((n+1:ℝ) * (1-WTA.distribution μ L (L w))^n)) := by
  classical
  have win : ∀ᵐ v ∂WTA.iidLaw μ (n+1), v ∈ cell L (J v) := by
    filter_upwards [hmin,hd] with v hv hj j
    exact lt_of_le_of_ne (hv _) (fun e => Fin.succAbove_ne _ _ (hj e.symm))
  have mj : Measurable (fun v : Fin (n+1) → Ω => v (J v)) := by
    exact (measurable_from_prod_countable_left (f := fun z : (Fin (n+1) → Ω) × Fin (n+1) => z.1 z.2)
      (fun i => measurable_pi_apply i)).comp (measurable_id.prodMk hJ)
  have dist : Measurable (WTA.distribution μ L) := by
    apply Monotone.measurable
    exact fun x y h => measureReal_mono (fun z hz => hz.trans h)
  let w (z : Ω) := (n+1:ℝ)*(1-WTA.distribution μ L (L z))^n
  have mw : Measurable w := measurable_const.mul ((measurable_const.sub (dist.comp hm)).pow_const _)
  have pos (z : Ω) : 0 ≤ w z := mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr measureReal_le_one) _)
  have iw : Integrable w μ := Integrable.of_bound mw.aestronglyMeasurable (n+1:ℝ) (by
    filter_upwards with z
    rw [Real.norm_of_nonneg (pos z)]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (sub_nonneg.mpr measureReal_le_one) (by dsimp [WTA.distribution]; linarith [measureReal_nonneg (μ := μ) (s := {v | L v ≤ L z})])))
  ext A hA
  rw [Measure.map_apply mj hA,withDensity_apply _ hA]
  have h := winner_integral μ L hm J hJ win (A.indicator (fun _ => (1:ℝ)))
    (measurable_const.indicator hA) ((integrable_const _).indicator hA)
  have lhs : (∫ v, A.indicator (fun _ => (1:ℝ)) (v (J v)) ∂WTA.iidLaw μ (n+1)) =
      (WTA.iidLaw μ (n+1)).real ((fun v => v (J v)) ⁻¹' A) := by
    exact integral_indicator_one (mj hA)
  rw [lhs] at h
  have rhs : (n+1:ℝ) * (∫ z, A.indicator (fun _ => (1:ℝ)) z * (1-WTA.distribution μ L (L z))^n ∂μ) =
      ∫ z in A, w z ∂μ := by
    rw [←integral_const_mul,←integral_indicator hA]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ A <;> simp [w,Set.indicator,hz]
  rw [rhs] at h
  rw [← ofReal_integral_eq_lintegral_ofReal iw.integrableOn (ae_of_all _ pos),←h,ofReal_measureReal]


theorem exp_81_gap : 2800 < Real.exp (81/10) := by
  have h : (27/10:ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc
    (2800:ℝ) < (27/10:ℝ)^8 := by norm_num
    _ ≤ (Real.exp 1)^8 := pow_le_pow_left₀ (by norm_num) h.le _
    _ = Real.exp 8 := by rw [←Real.exp_nat_mul]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by norm_num)

/-- Fixed total-loss gap and per-token gap are separate hypotheses. The
first pair of weights falsifies the token-count multiplier on a total gap;
the last bound gives the valid matrix of eight per-token comparisons. -/
theorem fixed_total_gap_counterexample :
    let a : Fin 2 → ℝ := ![0,1/10]
    let dist := ∑ i, |WTA.weight a i - (if i = 0 then (1:ℝ) else 0)|
    dist = 2/(1+Real.exp (1/10)) ∧ 9/10 < dist ∧
      2 * Real.exp (-(81*(1/10))) < 1/1000 ∧
      14 * Real.exp (-(81*(1/10))) < 5/1000 := by
  let a : Fin 2 → ℝ := ![0,1/10]
  let e := Real.exp (1/10)
  have he : 0 < e := Real.exp_pos _
  have hs : 0 < 1+e := by positivity
  have h0 : WTA.weight a 0 = e / (1+e) := by
    simp only [WTA.weight,WTA.partition,Fin.sum_univ_two,a,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
      neg_zero,Real.exp_zero,Real.exp_neg]
    dsimp [e]
    field_simp <;> ring
  have h1 : WTA.weight a 1 = 1/(1+e) := by
    simp only [WTA.weight,WTA.partition,Fin.sum_univ_two,a,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,
      neg_zero,Real.exp_zero,Real.exp_neg]
    dsimp [e]
    field_simp <;> ring
  let d := ∑ i, |WTA.weight a i - (if i = 0 then (1:ℝ) else 0)|
  have exactD : d = 2/(1+e) := by
    dsimp only [d]
    rw [Fin.sum_univ_two,h0,h1]
    simp only [if_true,if_neg (by decide : (1:Fin 2) ≠ 0),sub_zero,
      abs_of_nonpos (sub_nonpos.mpr ((div_le_one hs).mpr (by linarith : e ≤ 1+e))),
      abs_of_nonneg (by positivity : 0 ≤ 1/(1+e))]
    field_simp
    ring
  have eu : e ≤ 10/9 := by
    have x := Real.add_one_le_exp (-(1/10:ℝ))
    rw [Real.exp_neg,←one_div] at x
    have h := (le_div_iff₀ he).mp x
    linarith
  have p := exp_81_gap
  change d = _ ∧ _ < d ∧ _ ∧ _
  rw [exactD]
  refine ⟨rfl,(lt_div_iff₀ hs).mpr (by nlinarith),?_,?_⟩ <;>
    rw [show (81:ℝ)*(1/10) = 81/10 by norm_num,Real.exp_neg,←div_eq_mul_inv] <;>
    apply (div_lt_iff₀ (Real.exp_pos _)).mpr <;> linarith

end CoRe.WinnerLaw
