import CoRe.WTA
import Mathlib.Probability.CDF
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal Interval

namespace CoRe.SpectralRisk

/-- Generalized inverse on the open unit interval. Values at the endpoints
do not affect any displayed integral. -/
def quantile (μ : Measure ℝ) (u : ℝ) :=
  if u ∈ Ioo (0:ℝ) 1 then sInf {x | u ≤ cdf μ x} else 0

theorem quantile_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {u : ℝ}
    (hu : u ∈ Ioo (0:ℝ) 1) (x : ℝ) : quantile μ u ≤ x ↔ u ≤ cdf μ x := by
  let S := {y | u ≤ cdf μ y}
  obtain ⟨z,hz⟩ := ((tendsto_cdf_atTop μ).eventually_const_lt hu.2).exists
  have neS : S.Nonempty := ⟨z,hz.le⟩
  obtain ⟨y,hy⟩ := ((tendsto_cdf_atBot μ).eventually_lt_const hu.1).exists
  have low : BddBelow S := ⟨y, fun t ht => le_of_not_gt (fun h => not_le_of_gt hy (ht.trans ((monotone_cdf μ) h.le)))⟩
  rw [quantile,if_pos hu]
  change sInf S ≤ x ↔ _
  refine ⟨fun h => ?_,fun h => csInf_le low h⟩
  have approx (v : ℝ) (hv : x < v) : u ≤ cdf μ v := by
    obtain ⟨t,ht,hv'⟩ := exists_lt_of_csInf_lt neS (h.trans_lt hv)
    exact ht.trans ((monotone_cdf μ) hv'.le)
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds (x := u) (f := 𝓝[>] x))
    (continuousWithinAt_Ioi_iff_Ici.mpr ((cdf μ).right_continuous x))
  exact eventually_nhdsWithin_of_forall (fun v hv => approx v hv)

theorem measurable_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] : Measurable (quantile μ) := by
  apply measurable_of_Iic
  intro x
  have eq : quantile μ ⁻¹' Iic x = (Ioo (0:ℝ) 1 ∩ Iic (cdf μ x)) ∪
      (if 0 ≤ x then (Ioo (0:ℝ) 1)ᶜ else ∅) := by
    ext u
    by_cases hu : u ∈ Ioo (0:ℝ) 1
    · by_cases hx : 0 ≤ x <;> simp [hu,hx,quantile_le hu x]
    · by_cases hx : 0 ≤ x <;> simp [quantile,hu,hx]
  rw [eq]
  exact (measurableSet_Ioo.inter measurableSet_Iic).union (by split_ifs <;> measurability)

def weight (n : ℕ) (u : ℝ) := (n+1:ℝ)*(1-u)^n
def unitDensity (n : ℕ) := (volume.restrict (Ioo (0:ℝ) 1)).withDensity (fun u => ENNReal.ofReal (weight n u))

theorem weight_tail (n : ℕ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    (∫ u in Ioo v 1, weight n u) = (1-v)^(n+1) := by
  have ioc : (Ioo v 1 : Set ℝ) =ᵐ[volume] Ioc v 1 := Ioo_ae_eq_Ioc
  rw [setIntegral_congr_set ioc,←intervalIntegral.integral_of_le hv.2]
  unfold weight
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_left (fun x : ℝ => x^n) 1,integral_pow]
  simp [show (n+1:ℝ) ≠ 0 by positivity]
  field_simp

theorem density_tail (n : ℕ) {v : ℝ} (hv : v ∈ Icc (0:ℝ) 1) :
    unitDensity n (Ioi v) = ENNReal.ofReal ((1-v)^(n+1)) := by
  have hset : Ioi v ∩ Ioo (0:ℝ) 1 = Ioo v 1 := by
    ext t; simp only [mem_inter_iff,mem_Ioi,mem_Ioo]; constructor
    · exact fun h => ⟨h.1,h.2.2⟩
    · exact fun h => ⟨h.1,hv.1.trans_lt h.1,h.2⟩
  rw [unitDensity,withDensity_apply _ measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,hset,←weight_tail n hv]
  rw [ofReal_integral_eq_lintegral_ofReal]
  · unfold weight
    apply ContinuousOn.integrableOn_Icc (by fun_prop) |>.mono_set Ioo_subset_Icc_self
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr ht.2.le) n)

theorem density_supported (n : ℕ) : ∀ᵐ u ∂unitDensity n, u ∈ Ioo (0:ℝ) 1 := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact ae_restrict_mem measurableSet_Ioo

instance probability_density (n : ℕ) : IsProbabilityMeasure (unitDensity n) := by
  constructor
  have h : (Set.univ : Set ℝ) =ᵐ[unitDensity n] Ioi 0 := by
    filter_upwards [density_supported n] with u hu
    change (u ∈ (Set.univ : Set ℝ)) = (0 < u)
    exact propext ⟨fun _ => hu.1,fun _ => Set.mem_univ u⟩
  rw [measure_congr h,density_tail n (by constructor <;> norm_num)]
  simp


/-- Pushing the Beta(1,n+1) density through the generalized inverse gives
the actual minimum law of iid losses, including discrete losses and ties. -/
theorem minimum_pushforward {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (L : Ω → ℝ) (hm : Measurable L) (n : ℕ) :
    (unitDensity n).map (quantile (μ.map L)) =
      (WTA.iidLaw μ (n+1)).map (fun v => WTA.best (fun i => L (v i))) := by
  let P := μ.map L
  have : IsProbabilityMeasure P := Measure.isProbabilityMeasure_map hm.aemeasurable
  let Q := quantile P
  have qm : Measurable Q := measurable_quantile P
  let B (v : Fin (n+1) → Ω) := WTA.best (fun i => L (v i))
  have bm : Measurable B := by
    simp only [B,WTA.best,Finset.inf'_univ_eq_ciInf]
    exact Measurable.iInf fun i => hm.comp (measurable_pi_apply i)
  have pl := Measure.isProbabilityMeasure_map (μ := unitDensity n) qm.aemeasurable
  have pr := Measure.isProbabilityMeasure_map (μ := WTA.iidLaw μ (n+1)) bm.aemeasurable
  change (unitDensity n).map Q = (WTA.iidLaw μ (n+1)).map B
  apply Measure.ext_of_Iic
  intro y
  have F : cdf P y = WTA.distribution μ L y := by
    dsimp [P,WTA.distribution]
    rw [cdf_eq_real,Measure.real,Measure.map_apply hm measurableSet_Iic]
    rfl
  have ae : Q ⁻¹' Ioi y =ᵐ[unitDensity n] Ioi (cdf P y) := by
    filter_upwards [density_supported n] with u hu
    change (y < Q u) = (cdf P y < u)
    exact propext (lt_iff_lt_of_le_iff_le (quantile_le hu y))
  have t : ((unitDensity n).map Q).real (Ioi y) = ((WTA.iidLaw μ (n+1)).map B).real (Ioi y) := by
    simp only [Measure.real,Measure.map_apply qm measurableSet_Ioi,Measure.map_apply bm measurableSet_Ioi]
    rw [measure_congr ae,density_tail n ⟨cdf_nonneg P y,cdf_le_one P y⟩,ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr (cdf_le_one P y)) _)]
    change _ = (WTA.iidLaw μ (n+1)).real {v | y < WTA.best (fun i => L (v i))}
    rw [WTA.iid_minimum_tail,WTA.survival_eq_one_sub μ L hm,F]
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
  change ((unitDensity n).map Q).real (Iic y) = ((WTA.iidLaw μ (n+1)).map B).real (Iic y)
  rw [←compl_Ioi,probReal_compl_eq_one_sub measurableSet_Ioi,probReal_compl_eq_one_sub measurableSet_Ioi,t]

theorem spectral_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (L : Ω → ℝ) (hm : Measurable L) (n : ℕ) :
    WTA.iidRisk μ L n = ∫ u in Ioo (0:ℝ) 1, quantile (μ.map L) u * ((n+1:ℝ)*(1-u)^n) := by
  let P := μ.map L
  have : IsProbabilityMeasure P := Measure.isProbabilityMeasure_map hm.aemeasurable
  have h := congrArg (fun m : Measure ℝ => ∫ x, x ∂m) (minimum_pushforward μ L hm n)
  have b : Measurable (fun v : Fin (n+1) → Ω => WTA.best (fun i => L (v i))) := by
    simp only [WTA.best,Finset.inf'_univ_eq_ciInf]
    exact Measurable.iInf fun i => hm.comp (measurable_pi_apply i)
  change (∫ x, x ∂(unitDensity n).map (quantile P)) =
      ∫ x, x ∂(WTA.iidLaw μ (n+1)).map (fun v => WTA.best (fun i => L (v i))) at h
  rw [integral_map (f := fun x : ℝ => x) (measurable_quantile P).aemeasurable aestronglyMeasurable_id,
      integral_map (f := fun x : ℝ => x) b.aemeasurable aestronglyMeasurable_id] at h
  rw [WTA.iidRisk,←h,unitDensity,integral_withDensity_eq_integral_toReal_smul (by unfold weight; fun_prop)
    (ae_of_all _ (fun u => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have w : 0 ≤ weight n u := mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hu.2.le) n)
  change (ENNReal.ofReal (weight n u)).toReal * quantile P u = quantile P u * weight n u
  rw [ENNReal.toReal_ofReal w,mul_comm]

end CoRe.SpectralRisk
