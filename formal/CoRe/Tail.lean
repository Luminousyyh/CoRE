import CoRe.RegularVariation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter MeasureTheory
open scoped Topology ENNReal

noncomputable section
namespace CoRe.Tail

/-- Multiplicative regular variation of a cumulative law at the origin. -/
def RegularAtZero (G : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => G (c*u) / G u) (𝓝[>] 0) (𝓝 (c^a))

/-- A positive slowly varying factor times a power has the required rescaling
limit; positivity holds eventually, not just on the evaluation grid. -/
theorem of_slowly_varying (L G : ℝ → ℝ) {a : ℝ}
    (hpos : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < L u)
    (hG : ∀ᶠ u in 𝓝[>] (0:ℝ), G u = u^a * L u)
    (hL : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => L (c*u) / L u) (𝓝[>] 0) (𝓝 1)) :
    RegularAtZero G a ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < G u := by
  constructor
  · intro c hc
    have mul0 : Tendsto (fun u : ℝ => c*u) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul c
      · filter_upwards [self_mem_nhdsWithin] with u hu using mul_pos hc hu
    have h := (hL c hc).const_mul (c^a)
    rw [mul_one] at h
    apply h.congr'
    filter_upwards [mul0.eventually hG,hG,hpos,self_mem_nhdsWithin] with u gu hu pu u0
    rw [gu,hu,Real.mul_rpow hc.le u0.le]
    field_simp [(Real.rpow_pos_of_pos u0 a).ne',pu.ne']
  · filter_upwards [hG,hpos,self_mem_nhdsWithin] with u e h u0
    rw [e]
    exact mul_pos (Real.rpow_pos_of_pos u0 a) h

/-- Monotonicity, boundedness and the local doubling estimate imply a global
polynomial majorant of G(tx)/G(x). No Potter bound is assumed. -/
theorem polynomial_majorant {G : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (hg : Monotone G)
    (hunit : ∀ x, G x ∈ Icc 0 1) (hpos : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < G u)
    (hreg : RegularAtZero G a) :
    ∃ m : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → ∀ x : ℝ, 0 < x →
      G (t*x)/G x ≤ C * (1+t^m) := by
  have lim := hreg 2 (by norm_num)
  obtain ⟨d,hd,hu⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (Filter.Eventually.and hpos (lim.eventually_lt_const (lt_add_one ((2:ℝ)^a))))
  have gd : 0 < G d := (hu ⟨hd,le_rfl⟩).1
  have pos (x : ℝ) (hx : 0 < x) : 0 < G x := by
    rcases le_total x d with h|h
    · exact (hu ⟨hx,h⟩).1
    · exact gd.trans_le (hg h)
  let B := max ((2:ℝ)^a+1) (1 / G d)
  have Bpos : 0 < B := lt_of_lt_of_le (by positivity : (0:ℝ)<2^a+1) (le_max_left _ _)
  have doubling (x : ℝ) (hx : 0 < x) : G (2*x) ≤ B * G x := by
    rcases le_total x d with h|h
    · exact ((div_le_iff₀ (pos x hx)).mp (le_trans (hu ⟨hx,h⟩).2.le (le_max_left _ _)))
    · have b : 1 ≤ B * G d := (div_le_iff₀ gd).mp (le_max_right _ _)
      exact (hunit _).2.trans (b.trans (mul_le_mul_of_nonneg_left (hg h) Bpos.le))
  obtain ⟨m,hm⟩ := exists_nat_pow_near (x := max 1 B) (le_max_left _ _) (by norm_num : (1:ℝ)<2)
  let M := m+1
  have BM : B ≤ (2:ℝ)^M := (le_max_right _ _).trans hm.2.le
  have iter (x : ℝ) (hx : 0 < x) (k : ℕ) : G (2^k*x) ≤ ((2:ℝ)^M)^k*G x := by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' (2:ℝ),mul_assoc,pow_succ' ((2:ℝ)^M),mul_assoc]
      exact (doubling _ (mul_pos (pow_pos (by norm_num) _) hx)).trans
        ((mul_le_mul_of_nonneg_right BM (hunit _).1).trans (mul_le_mul_of_nonneg_left ih (by positivity)))
  refine ⟨M,2^M,by positivity,?_⟩
  intro t ht x hx
  apply (div_le_iff₀ (pos x hx)).mpr
  rcases le_total t 1 with h|h
  · have small := hg (show t*x ≤ x by nlinarith)
    have hm1 : (1:ℝ) ≤ 2^M := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    exact small.trans (le_mul_of_one_le_left (hunit _).1 (one_le_mul_of_one_le_of_one_le hm1 (by linarith [pow_nonneg ht M])))
  · obtain ⟨n,low,high⟩ := exists_nat_pow_near h (by norm_num : (1:ℝ)<2)
    have hpow : ((2:ℝ)^M)^n ≤ t^M := by
      rw [← pow_mul, Nat.mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) low _
    have k := (hg (mul_le_mul_of_nonneg_right high.le hx.le)).trans (iter x hx (n+1))
    rw [pow_succ' ((2:ℝ)^M)] at k
    exact k.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (hunit _).1)

def cutoff (x t : ℝ) := 1 - Real.exp (-t*x)

theorem cutoff_scale {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x => cutoff x t / x) (𝓝[>] 0) (𝓝 t) := by
  have h : HasDerivAt (fun x : ℝ => 1 - Real.exp (-t*x)) t 0 := by
    have hh := (hasDerivAt_const (0:ℝ) (1:ℝ)).sub (((hasDerivAt_id (0:ℝ)).const_mul (-t)).exp)
    simpa [Pi.sub_def,Function.comp_def,id_def] using hh
  have hh := h.tendsto_slope_zero_right
  simpa [cutoff,smul_eq_mul,div_eq_inv_mul,sub_sub_cancel] using hh

/-- The exponential cutoff approaches its linear scaling. Monotonicity turns
pointwise regular variation into the required squeeze at moving arguments. -/
theorem cutoff_ratio {G : ℝ → ℝ} {a t : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hg : Monotone G) (hreg : RegularAtZero G a) (hpos : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < G x) :
    Tendsto (fun x => G (cutoff x t) / G x) (𝓝[>] 0) (𝓝 (t^a)) := by
  let g := fun v : ℝ => v^a
  have cv : ContinuousAt g t := Real.continuousAt_rpow_const _ _ (.inl ht.ne')
  have c := cutoff_scale ht
  rw [tendsto_order]
  constructor
  · intro v hv
    have loc : {s : ℝ | v < s^a} ∈ 𝓝 t := cv.eventually_const_lt hv
    obtain ⟨d,hd,hdsub⟩ := Metric.mem_nhds_iff.mp loc
    let z := t - min (d/2) (t/2)
    have zt : z < t := sub_lt_self _ (lt_min (by linarith) (by linarith))
    have zp : 0 < z := by dsimp [z]; linarith [min_le_right (d/2) (t/2)]
    have dz : z ∈ Metric.ball t d := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr zt)]
      dsimp [z]; linarith [min_le_left (d/2) (t/2)]
    filter_upwards [(hreg z zp).eventually_const_lt (hdsub dz), c.eventually_const_lt zt,
      self_mem_nhdsWithin,hpos] with x h h' hx hxG
    exact h.trans_le (div_le_div_of_nonneg_right (hg ((lt_div_iff₀ hx).mp h').le) hxG.le)
  · intro v hv
    have loc : {s : ℝ | s^a < v} ∈ 𝓝 t := cv.eventually_lt_const hv
    obtain ⟨d,hd,hdsub⟩ := Metric.mem_nhds_iff.mp loc
    let z := t+d/2
    have zt : t < z := by dsimp [z]; linarith
    have dz : z ∈ Metric.ball t d := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr zt)]
      dsimp [z]; linarith
    filter_upwards [(hreg z (ht.trans zt)).eventually_lt_const (hdsub dz),c.eventually_lt_const zt,
      self_mem_nhdsWithin,hpos] with x h h' hx hxG
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (hg ((div_lt_iff₀ hx).mp h').le) hxG.le) h

/-- A single exponential threshold integrates to the exact binomial failure
probability, including p=0 and p=1. -/
theorem exponential_tail_kernel {p : ℝ} (hp : p ∈ Icc 0 1) (n : ℕ) (hn : 0 < n) :
    (∫ t : ℝ in Ioi 0, (if p ≤ cutoff (1/(n:ℝ)) t then Real.exp (-t) else 0)) = (1-p)^n := by
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  rcases eq_or_lt_of_le hp.2 with h|h
  · subst p
    have no (t : ℝ) : ¬ (1:ℝ) ≤ cutoff (1/(n:ℝ)) t := by
      dsimp [cutoff]; linarith [Real.exp_pos (-t*(1/(n:ℝ)))]
    simp only [if_neg (no _),integral_zero,sub_self,zero_pow hn.ne']
  · let q := 1-p
    have hq : 0 < q := sub_pos.mpr h
    have hq1 : q ≤ 1 := by dsimp [q]; linarith [hp.1]
    let c := -(n:ℝ)*Real.log q
    have hc : 0 ≤ c := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr npos.le) (Real.log_nonpos hq.le hq1)
    have iff' (t : ℝ) : p ≤ cutoff (1/(n:ℝ)) t ↔ c ≤ t := by
      change p ≤ 1-Real.exp (-t*(1/(n:ℝ))) ↔ _
      rw [show p ≤ 1-Real.exp (-t*(1/(n:ℝ))) ↔ Real.exp (-t/(n:ℝ)) ≤ q by dsimp [q]; rw [mul_one_div]; constructor <;> intro h <;> linarith,
        ← Real.le_log_iff_exp_le hq, div_le_iff₀ npos]
      dsimp [c]; constructor <;> intro h <;> linarith [mul_comm (Real.log q) (n:ℝ)]
    have ef : (fun t => if p ≤ cutoff (1/(n:ℝ)) t then Real.exp (-t) else 0) =
        (Ici c).indicator (fun t => Real.exp (-t)) := by
      ext t; simp only [iff',Set.indicator,Set.mem_Ici]
    rw [ef,integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici]
    have hsets : (Ici c ∩ Ioi 0 : Set ℝ) =ᵐ[volume] Ioi c := by
      filter_upwards [Ioi_ae_eq_Ici (μ := volume) (a := c)] with t ht
      change (c < t) = (c ≤ t) at ht
      change (c ≤ t ∧ 0 < t) = (c < t)
      apply propext
      rw [← ht]
      exact ⟨And.left,fun h => ⟨h,hc.trans_lt h⟩⟩
    rw [setIntegral_congr_set hsets,integral_exp_neg_Ioi]
    simp only [c, neg_mul, neg_neg, Real.exp_nat_mul, Real.exp_log hq]
    rfl

/-- Integration with respect to the original puzzle distribution followed by
Fubini gives the exact rescaled CDF kernel, prior to any asymptotics. -/
theorem exact_transform {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → ℝ) (hm : Measurable p) (hp : ∀ᵐ x ∂μ, p x ∈ Icc 0 1) (n : ℕ) (hn : 0 < n) :
    (∫ x, (1-p x)^n ∂μ) = ∫ t : ℝ in Ioi 0, Real.exp (-t) *
      μ.real {x | p x ≤ cutoff (1/(n:ℝ)) t} := by
  let ν := volume.restrict (Ioi (0:ℝ))
  let E := {z : Ω × ℝ | p z.1 ≤ cutoff (1/(n:ℝ)) z.2}
  have hE : MeasurableSet E := by dsimp [E,cutoff]; apply measurableSet_le (hm.comp measurable_fst); fun_prop
  let f (x : Ω) (t : ℝ) := if p x ≤ cutoff (1/(n:ℝ)) t then Real.exp (-t) else 0
  have hI : Integrable (Function.uncurry f) (μ.prod ν) := by
    change Integrable (E.indicator (fun z : Ω × ℝ => Real.exp (-z.2))) (μ.prod ν)
    exact ((integrableOn_exp_neg_Ioi 0).comp_snd μ).indicator hE
  calc
    _ = ∫ x, ∫ t, f x t ∂ν ∂μ := integral_congr_ae (hp.mono fun x hx => (exponential_tail_kernel hx n hn).symm)
    _ = ∫ t, ∫ x, f x t ∂μ ∂ν := integral_integral_swap hI
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with t
      have hs := measurableSet_le hm (measurable_const (a := cutoff (1/(n:ℝ)) t))
      change (∫ x, ({x | p x ≤ cutoff (1/(n:ℝ)) t} : Set Ω).indicator (fun _ => Real.exp (-t)) x ∂μ) = _
      rw [integral_indicator_const _ hs,smul_eq_mul,mul_comm]

/-- Gamma(a+1) is obtained by dominated convergence for the exact failure
transform. The asserted lower-tail hypothesis can contain any positive
slowly varying factor; its doubling bound is *derived* above. -/
theorem failure_regular_variation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : Ω → ℝ) (hm : Measurable p)
    (hp : ∀ᵐ x ∂μ, p x ∈ Icc 0 1) {a : ℝ} (ha : 0 < a) (L : ℝ → ℝ)
    (hpos : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < L u)
    (htail : ∀ᶠ u in 𝓝[>] (0:ℝ), μ.real {x | p x ≤ u} = u^a * L u)
    (hL : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => L (c*u)/L u) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun n : ℕ => (∫ x, (1-p x)^n ∂μ) /
      ((1/(n:ℝ))^a * L (1/(n:ℝ)))) atTop (𝓝 (Real.Gamma (a+1))) := by
  let G (u : ℝ) := μ.real {x | p x ≤ u}
  have monoG : Monotone G := fun u v h => measureReal_mono (fun x hx => le_trans hx h)
  have unitG (u : ℝ) : G u ∈ Icc 0 1 := ⟨measureReal_nonneg,measureReal_le_one⟩
  obtain ⟨reg,pos⟩ := of_slowly_varying L G hpos htail hL
  obtain ⟨M,C,hC,bound⟩ := polynomial_majorant ha monoG unitG pos reg
  let x (n : ℕ) := 1 / (n:ℝ)
  have limx : Tendsto x atTop (𝓝[>] 0) := by
    simpa [x,one_div,Function.comp_def] using tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  let f (n : ℕ) (t : ℝ) := Real.exp (-t) * (G (cutoff (x n) t) / G (x n))
  let g (t : ℝ) := Real.exp (-t)*t^a
  let ν := volume.restrict (Ioi (0:ℝ))
  let B (t : ℝ) := C * (Real.exp (-t) + Real.exp (-t)*t^M)
  have iM : IntegrableOn (fun t : ℝ => Real.exp (-t)*t^M) (Ioi 0) := by
    have hc := Real.GammaIntegral_convergent (s := (M:ℝ)+1) (by positivity)
    simpa using hc
  have iB : Integrable B ν := ((integrableOn_exp_neg_Ioi 0).add iM).const_mul C
  have point n : ∀ᵐ t ∂ν, ‖f (n+1) t‖ ≤ B t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    have xp : 0 < x (n+1) := by dsimp [x]; positivity
    have hcu : cutoff (x (n+1)) t ≤ t*x (n+1) := by
      have e := Real.add_one_le_exp (-t*x (n+1))
      dsimp [cutoff]; linarith
    have nonneg := div_nonneg (unitG (cutoff (x (n+1)) t)).1 (unitG (x (n+1))).1
    change ‖Real.exp (-t) * (G (cutoff (x (n+1)) t) / G (x (n+1)))‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le nonneg)]
    apply (mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right (monoG hcu) (unitG _).1).trans
      (bound t ht.le (x (n+1)) xp)) (Real.exp_pos _).le).trans
    dsimp [B]; apply le_of_eq; ring
  have hg : ∀ᵐ t ∂ν, Tendsto (fun n => f n t) atTop (𝓝 (g t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact ((cutoff_ratio ha ht monoG reg pos).comp limx).const_mul _
  have hf (n : ℕ) : AEStronglyMeasurable (f n) ν :=
    (by dsimp [f]; have hg : Measurable G := monoG.measurable; unfold cutoff; fun_prop : Measurable (f n)).aestronglyMeasurable
  have hconv := tendsto_integral_filter_of_dominated_convergence B (Eventually.of_forall hf)
    (by
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      exact point n) iB hg
  have gi : (∫ t, g t ∂ν) = Real.Gamma (a+1) := by
    rw [Real.Gamma_eq_integral (by linarith : 0 < a+1)]; simp [ν,g]
  rw [gi] at hconv
  apply hconv.congr'
  filter_upwards [eventually_gt_atTop 0,limx.eventually htail] with n hn he
  have hconst : (∫ t, f n t ∂ν) =
        (∫ t : ℝ in Ioi 0, Real.exp (-t)*G (cutoff (x n) t)) / G (x n) := by
    simp only [f,mul_div_assoc,←integral_div,ν]
  rw [hconst,←exact_transform μ p hm hp n hn]
  rw [show G (x n) = _ from he]


/-- The same conclusion holds under asymptotic equivalence to the specified
slowly varying factor, with no eventual equality of the two tails. -/
theorem failure_asymptotic_equivalence {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : Ω → ℝ) (hm : Measurable p)
    (hp : ∀ᵐ x ∂μ, p x ∈ Icc 0 1) {a : ℝ} (ha : 0 < a) (L : ℝ → ℝ)
    (hpos : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < L u)
    (htail : Tendsto (fun u : ℝ => μ.real {x | p x ≤ u} / (u^a * L u)) (𝓝[>] 0) (𝓝 1))
    (hL : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => L (c*u)/L u) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun n : ℕ => (∫ x, (1-p x)^n ∂μ) /
      ((1/(n:ℝ))^a * L (1/(n:ℝ)))) atTop (𝓝 (Real.Gamma (a+1))) := by
  let R (u : ℝ) := μ.real {x | p x ≤ u} / (u^a*L u)
  have hr : Tendsto R (𝓝[>] 0) (𝓝 1) := htail
  have hRp : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < R u := hr.eventually_const_lt zero_lt_one
  let L' (u : ℝ) := R u*L u
  have hpos' : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < L' u :=
    hRp.and hpos |>.mono fun _ h => mul_pos h.1 h.2
  have eq' : ∀ᶠ u in 𝓝[>] (0:ℝ), μ.real {x | p x ≤ u} = u^a * L' u := by
    filter_upwards [self_mem_nhdsWithin,hpos] with u hu hpu
    dsimp [L',R]
    field_simp [hpu.ne',(Real.rpow_pos_of_pos hu a).ne']
  have slow' (c : ℝ) (hc : 0 < c) :
      Tendsto (fun u : ℝ => L' (c*u) / L' u) (𝓝[>] 0) (𝓝 1) := by
    have mul0 : Tendsto (fun u : ℝ => c*u) (𝓝[>] 0) (𝓝[>] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      constructor
      · simpa using ((tendsto_id (x := 𝓝 (0:ℝ))).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul c
      · filter_upwards [self_mem_nhdsWithin] with u hu using mul_pos hc hu
    have h := ((hr.comp mul0).div hr one_ne_zero).mul (hL c hc)
    simpa [L',div_mul_div_comm,Function.comp_def] using h
  have h := failure_regular_variation μ p hm hp ha L' hpos' eq' slow'
  let x (n : ℕ) := 1 / (n:ℝ)
  have xn : Tendsto x atTop (𝓝[>] 0) := by
    simpa [x,one_div,Function.comp_def] using tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hprod := h.mul (hr.comp xn)
  rw [mul_one] at hprod
  apply hprod.congr'
  filter_upwards [xn.eventually hRp,xn.eventually hpos,eventually_gt_atTop 0] with n hn hpL n0
  change _ / (x n ^ a * (R (x n)*L (x n))) * R (x n) = _ / (x n ^ a * L (x n))
  field_simp [hn.ne',hpL.ne']

/-- First feasible integer budget for a strictly positive target. The zero
default is irrelevant whenever a feasible budget exists. -/
def required (F : ℕ → ℝ) (η : ℝ) : ℕ := by
  classical
  exact if h : ∃ n, F n ≤ η then Nat.find h else 0

theorem required_spec {F : ℕ → ℝ} {η : ℝ} (h : ∃ n, F n ≤ η) :
    F (required F η) ≤ η ∧ ∀ m < required F η, η < F m := by
  classical
  simp only [required,dif_pos h]
  exact ⟨Nat.find_spec h,fun m hm => lt_of_not_ge (Nat.find_min h hm)⟩

/-- Asymptotic inversion of the actual first integer budget of a monotone
failure curve. The first crossing is squeezed between adjacent integers. -/
theorem required_asymptotic (F : ℕ → ℝ) (hmono : Antitone F) {a C : ℝ}
    (ha : 0 < a) (hC : 0 < C) (hF : Tendsto (fun n : ℕ => F n * (n:ℝ)^a) atTop (𝓝 C)) :
    Tendsto (fun η : ℝ => (required F η : ℝ) / (C/η)^(1/a)) (𝓝[>] 0) (𝓝 1) := by
  have f0 : Tendsto F atTop (𝓝 0) := by
    have h := hF.mul ((tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
    simp [Real.rpow_neg hnp.le, (Real.rpow_pos_of_pos hnp a).ne']
  have fpos (n : ℕ) : 0 < F n := by
    obtain ⟨k,hk,hn⟩ := ((hF.eventually_const_lt hC).and (eventually_ge_atTop n)).exists
    exact (pos_of_mul_pos_left hk (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_le (hmono hn)
  have feasible {η : ℝ} (hη : 0 < η) : ∃ n, F n ≤ η :=
    (f0.eventually_lt_const hη).exists.imp fun _ h => h.le
  have rTop : Tendsto (required F) (𝓝[>] (0:ℝ)) atTop := by
    rw [tendsto_atTop]
    intro n
    have near : ∀ᶠ η in 𝓝[>] (0:ℝ), η < F n := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (fpos n))
    filter_upwards [self_mem_nhdsWithin,near] with η hη hηn
    by_contra! hn
    exact (not_lt_of_ge (hmono hn.le)) (lt_of_le_of_lt (required_spec (feasible hη)).1 hηn)
  let k (η : ℝ) := required F η - 1
  have kTop : Tendsto k (𝓝[>] (0:ℝ)) atTop := 
    tendsto_atTop.mpr (fun n => (rTop.eventually (eventually_ge_atTop (n+1))).mono (fun η h => by dsimp [k]; omega))
  have kadj : ∀ᶠ η in 𝓝[>] (0:ℝ), required F η = k η + 1 :=
    (rTop.eventually (eventually_ge_atTop 1)).mono fun η h => by dsimp [k]; omega
  have kR : Tendsto (fun η => (k η : ℝ)) (𝓝[>] 0) atTop := tendsto_natCast_atTop_atTop.comp kTop
  have rat : Tendsto (fun η => (required F η : ℝ) / (k η:ℝ)) (𝓝[>] 0) (𝓝 1) := by
    have h := (kR.const_div_atTop (1:ℝ)).const_add 1
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [kadj,kTop.eventually (eventually_gt_atTop 0)] with η he hk
    rw [he,Nat.cast_add_one]
    field_simp [(Nat.cast_pos.mpr hk : (0:ℝ)<k η).ne']
  have upper := (hF.comp kTop).mul (rat.rpow_const (p := a) (.inl one_ne_zero))
  rw [Real.one_rpow,mul_one] at upper
  have sq : Tendsto (fun η : ℝ => η * (required F η:ℝ)^a) (𝓝[>] 0) (𝓝 C) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (hF.comp rTop) upper
    · filter_upwards [self_mem_nhdsWithin] with η hη
      exact mul_le_mul_of_nonneg_right (required_spec (feasible hη)).1 (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · filter_upwards [self_mem_nhdsWithin,kadj,kTop.eventually (eventually_gt_atTop 0)] with η hη he hk
      have hkR : 0 < (k η:ℝ) := Nat.cast_pos.mpr hk
      have hnR := Nat.cast_nonneg (α := ℝ) (required F η)
      have hprev := (required_spec (feasible hη)).2 (k η) (by omega)
      dsimp only [Function.comp_apply]
      rw [Real.div_rpow hnR hkR.le]
      calc
        η * _ ≤ F (k η) * (required F η:ℝ)^a := mul_le_mul_of_nonneg_right hprev.le (Real.rpow_nonneg hnR _)
        _ = _ := by field_simp [(Real.rpow_pos_of_pos hkR a).ne']
  have h := (sq.div_const C).rpow_const (p := 1/a) (.inl (div_ne_zero hC.ne' hC.ne'))
  rw [div_self hC.ne',Real.one_rpow] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with η hη
  have hn := Nat.cast_nonneg (α := ℝ) (required F η)
  rw [Real.div_rpow (mul_nonneg hη.le (Real.rpow_nonneg hn _)) hC.le,
    Real.mul_rpow hη.le (Real.rpow_nonneg hn _),←Real.rpow_mul hn,
    show a*(1/a)=1 by field_simp,Real.rpow_one,Real.div_rpow hC.le hη.le]
  field_simp [(Real.rpow_pos_of_pos hη _).ne',(Real.rpow_pos_of_pos hC _).ne']


/-- The pool-size corollary for the actual puzzle mixture and a lower-tail
constant. The width minimizes over integers and no monotonicity or scaling
assumptions on the unknown width are required. -/
theorem required_pool_asymptotic {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (p : Ω → ℝ) (hm : Measurable p)
    (hp : ∀ᵐ x ∂μ, p x ∈ Icc 0 1) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (htail : Tendsto (fun u : ℝ => μ.real {x | p x ≤ u}/u^a) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun η : ℝ => (required (RegularVariation.failure μ (p := p)) η : ℝ) /
      (Real.Gamma (a+1)*c/η)^(1/a)) (𝓝[>] 0) (𝓝 1) := by
  have ratio : Tendsto (fun u : ℝ => μ.real {x | p x ≤ u}/(u^a*c)) (𝓝[>] 0) (𝓝 1) := by
    simpa [div_div,div_self hc.ne'] using htail.div_const c
  have h := failure_asymptotic_equivalence μ p hm hp ha (fun _ => c) (Eventually.of_forall fun _ => hc)
    ratio (fun _ _ => by simpa [div_self hc.ne'] using (tendsto_const_nhds (x := (1:ℝ)) (f := 𝓝[>] (0:ℝ))))
  apply required_asymptotic _ (RegularVariation.failure_antitone μ hm hp) ha (mul_pos (Real.Gamma_pos_of_pos (by linarith)) hc)
  apply (h.mul_const c).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have npos : 0 < (n:ℝ) := by exact_mod_cast hn
  dsimp only [RegularVariation.failure]
  rw [Real.div_rpow zero_le_one npos.le,Real.one_rpow]
  field_simp [hc.ne',(Real.rpow_pos_of_pos npos a).ne']

end CoRe.Tail
