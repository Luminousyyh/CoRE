import CoRe.Tail
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

noncomputable section
open Filter Set MeasureTheory
open scoped Topology
namespace CoRe.LogTail

/-- Telescoping and Cesàro averaging convert increments to a linear trend. -/
theorem slope_of_increments (g : ℕ → ℝ) {l : ℝ}
    (h : Tendsto (fun k => g (k+1)-g k) atTop (𝓝 l)) :
    Tendsto (fun k : ℕ => g k / k) atTop (𝓝 l) := by
  have hh := h.cesaro.add (tendsto_const_div_atTop_nhds_zero_nat (g 0))
  simp only [Finset.sum_range_sub,add_zero] at hh
  apply hh.congr
  intro k
  ring

private theorem log_index : Tendsto (Nat.log 2) atTop atTop := by
  apply tendsto_atTop.2
  intro m
  filter_upwards [eventually_ge_atTop (2^m),eventually_gt_atTop 0] with n h hn
  exact (Nat.le_log_iff_pow_le (by decide) hn.ne').2 h

/-- Interpolate from dyadic widths using monotonicity on positive integers. -/
theorem interpolate (g : ℕ → ℝ) (hg : ∀ {i j}, 0 < i → i ≤ j → g j ≤ g i) {l : ℝ}
    (h : Tendsto (fun k : ℕ => g (2^k) / k) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => g n / (Nat.log 2 n : ℝ)) atTop (𝓝 l) := by
  have factor : Tendsto (fun k : ℕ => ((k:ℝ)+1)/k) atTop (𝓝 1) := by
    have h1 := (tendsto_natCast_div_add_atTop (1:ℝ)).inv₀ one_ne_zero
    simpa using h1
  have shift : Tendsto (fun k : ℕ => g (2^(k+1))/k) atTop (𝓝 l) := by
    have hs := (h.comp (tendsto_add_atTop_nat 1)).mul factor
    rw [mul_one] at hs
    apply hs.congr
    intro k
    simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one]
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (shift.comp log_index) (h.comp log_index)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_le_div_of_nonneg_right (hg hn (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le)
      (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_le_div_of_nonneg_right (hg (pow_pos (by decide) _) (Nat.pow_log_le_self 2 hn.ne'))
      (Nat.cast_nonneg _)

/-- Population logarithmic exponent for an arbitrary positive slowly varying
factor. The proof needs no limit of the factor itself. -/
theorem failure_exponent {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : Ω → ℝ) (hm : Measurable p) (hp : ∀ᵐ x ∂μ, p x ∈ Icc 0 1)
    {a : ℝ} (ha : 0 < a) (L : ℝ → ℝ) (hpos : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < L u)
    (htail : ∀ᶠ u in 𝓝[>] (0:ℝ), μ.real {x | p x ≤ u} = u^a*L u)
    (hL : ∀ c : ℝ, 0 < c → Tendsto (fun u : ℝ => L (c*u)/L u) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun n : ℕ => Real.log (∫ x, (1-p x)^n ∂μ) / Real.log n) atTop (𝓝 (-a)) := by
  let F : ℕ → ℝ := RegularVariation.failure μ (p := p)
  let u (k : ℕ) : ℝ := 1/(2:ℝ)^k
  have up (k : ℕ) : 0 < u k := by dsimp [u]; positivity
  have us (k : ℕ) : u (k+1) = (1/2)*u k := by dsimp [u]; rw [pow_succ]; ring
  have uto : Tendsto u atTop (𝓝[>] 0) := by
    simpa [u,one_div,Function.comp_def] using tendsto_inv_atTop_nhdsGT_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  have width : Tendsto (fun k : ℕ => (2:ℕ)^k) atTop atTop :=
    tendsto_atTop.2 fun m => (eventually_ge_atTop m).mono fun k hk =>
      hk.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have hpL := uto.eventually hpos
  have hpLs := (tendsto_add_atTop_nat 1).eventually hpL
  have dyL : Tendsto (fun k : ℕ => Real.log (L (u k))/k) atTop (𝓝 0) := by
    apply slope_of_increments
    have h := (((hL (1/2) (by norm_num)).comp uto).log one_ne_zero)
    rw [Real.log_one] at h
    apply h.congr'
    filter_upwards [hpL,hpLs] with k hk hs
    change Real.log (L ((1/2)*u k)/L (u k)) = _
    rw [←us,Real.log_div hs.ne' hk.ne']
  let R (k : ℕ) := F (2^k) / ((u k)^a*L (u k))
  have hR : Tendsto R atTop (𝓝 (Real.Gamma (a+1))) := by
    simpa [R,F,u,RegularVariation.failure,Function.comp_def] using
      (Tail.failure_regular_variation μ p hm hp ha L hpos htail hL).comp width
  have gamma : 0 < Real.Gamma (a+1) := Real.Gamma_pos_of_pos (by linarith)
  have hpR := hR.eventually_const_lt gamma
  have logR : Tendsto (fun k : ℕ => Real.log (R k)/k) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (hR.log gamma.ne').mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hFmono : Antitone F := RegularVariation.failure_antitone μ hm hp
  have dyFpos : ∀ᶠ k in atTop, 0 < F (2^k) := by
    filter_upwards [hpR,hpL] with k hr hl
    exact (div_pos_iff_of_pos_right (mul_pos (Real.rpow_pos_of_pos (up k) a) hl)).1 hr
  have fpos (n : ℕ) : 0 < F n := by
    obtain ⟨k,hk,hn⟩ := (dyFpos.and (width.eventually_ge_atTop n)).exists
    exact hk.trans_le (hFmono hn)
  have logU (k : ℕ) : Real.log (u k) = -(k:ℝ)*Real.log 2 := by simp [u,Real.log_pow]
  have dyF : Tendsto (fun k : ℕ => Real.log (F (2^k))/k) atTop (𝓝 (-a*Real.log 2)) := by
    have h := (logR.add dyL).add (tendsto_const_nhds (x := -a*Real.log 2))
    rw [zero_add,zero_add] at h
    apply h.congr'
    filter_upwards [hpL,eventually_gt_atTop 0] with k hl hk
    have eq : Real.log (R k) = Real.log (F (2^k)) -
        (a*(-(k:ℝ)*Real.log 2)+Real.log (L (u k))) := by
      dsimp only [R]
      rw [Real.log_div (fpos _).ne' (mul_pos (Real.rpow_pos_of_pos (up k) a) hl).ne',
        Real.log_mul (Real.rpow_pos_of_pos (up k) a).ne' hl.ne',Real.log_rpow (up k),logU]
    change Real.log (R k)/k + Real.log (L (u k))/k + _ = _
    rw [eq]
    field_simp
    ring
  have fn := interpolate (fun n => Real.log (F n))
    (fun {_ _} _ hij => Real.log_le_log (fpos _) (hFmono hij)) dyF
  have nd : Tendsto (fun k : ℕ => -Real.log ((2^k:ℕ):ℝ)/k) atTop (𝓝 (-Real.log 2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp [Real.log_pow, hk.ne',neg_div]
  have den := interpolate (fun n : ℕ => -Real.log (n:ℝ))
    (fun {i j} hi hij => neg_le_neg (Real.log_le_log (by exact_mod_cast hi) (by exact_mod_cast hij))) nd
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have lim := fn.div den.neg (by simpa using l2.ne')
  rw [neg_neg,mul_div_cancel_right₀ _ l2.ne'] at lim
  apply lim.congr'
  filter_upwards [log_index.eventually_gt_atTop 0] with n hn
  change (Real.log (F n)/_) / -(-Real.log n/_) = _
  dsimp [F,RegularVariation.failure]
  field_simp

end CoRe.LogTail
