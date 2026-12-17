import CoRe.Dynamics

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal BoundedContinuousFunction

noncomputable section
namespace CoRe.Transport

variable {X Z : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace Z]

def couplings (a b : ProbabilityMeasure X) : Set (ProbabilityMeasure (X × X)) :=
  {p | p.map measurable_fst.aemeasurable = a ∧ p.map measurable_snd.aemeasurable = b}

def pairCost : X × X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun p => dist p.1 p.2 ^ 2, by fun_prop⟩

def cost (p : ProbabilityMeasure (X × X)) := ∫ z : X × X, pairCost z ∂(p : Measure (X × X))

theorem product_coupling (a b : ProbabilityMeasure X) : a.prod b ∈ couplings a b := by
  constructor <;> apply ProbabilityMeasure.toMeasure_injective <;>
    simp [ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod]

theorem exists_optimal (a b : ProbabilityMeasure X) :
    ∃ p ∈ couplings a b, IsMinOn cost (couplings a b) p := by
  have hC : IsClosed (couplings a b) := (isClosed_eq
    (ProbabilityMeasure.continuous_map (continuous_fst (X := X) (Y := X))) continuous_const).inter
    (isClosed_eq (ProbabilityMeasure.continuous_map (continuous_snd (X := X) (Y := X))) continuous_const)
  exact hC.isCompact.exists_isMinOn ⟨a.prod b,product_coupling a b⟩
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction pairCost).continuousOn

def optimal (a b : ProbabilityMeasure X) := (exists_optimal a b).choose
def W₂ (a b : ProbabilityMeasure X) : ℝ := Real.sqrt (cost (optimal a b))

theorem optimal_couples (a b : ProbabilityMeasure X) : optimal a b ∈ couplings a b :=
  (exists_optimal a b).choose_spec.1

theorem optimal_le (a b : ProbabilityMeasure X) {p : ProbabilityMeasure (X × X)}
    (hp : p ∈ couplings a b) : cost (optimal a b) ≤ cost p :=
  (exists_optimal a b).choose_spec.2 hp

theorem cost_nonneg (p : ProbabilityMeasure (X × X)) : 0 ≤ cost p :=
  integral_nonneg fun z => sq_nonneg (dist z.1 z.2)

theorem W₂_sq (a b : ProbabilityMeasure X) : (W₂ a b)^2 = cost (optimal a b) :=
  Real.sq_sqrt (cost_nonneg _)

theorem W₂_separates (a b : ProbabilityMeasure X) (hz : W₂ a b = 0) : a = b := by
  let p := optimal a b
  have h0 : cost p = 0 := by rw [← W₂_sq, hz]; norm_num
  have he := (integral_eq_zero_iff_of_nonneg (μ := (p : Measure (X × X)))
    (f := (pairCost : X × X → ℝ)) (fun z => sq_nonneg _) (pairCost.integrable _)).mp h0
  have hmap : Prod.fst =ᵐ[(p : Measure (X × X))] Prod.snd := by
    filter_upwards [he] with z h
    change dist z.1 z.2 ^ 2 = 0 at h
    exact dist_eq_zero.mp (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp h)
  have hp := optimal_couples a b
  have eq : p.map measurable_fst.aemeasurable = p.map measurable_snd.aemeasurable :=
    ProbabilityMeasure.toMeasure_injective (Measure.map_congr hmap)
  exact hp.1.symm.trans (eq.trans hp.2)

def syncMap (F : X × Z → X) (p : (X × X) × Z) : X × X :=
  (F (p.1.1,p.2), F (p.1.2,p.2))

lemma measurable_sync {F : X × Z → X} (hF : Measurable F) : Measurable (syncMap F) := by
  unfold syncMap
  fun_prop

def sync (noise : ProbabilityMeasure Z) {F : X × Z → X} (hF : Measurable F)
    (p : ProbabilityMeasure (X × X)) := (p.prod noise).map (measurable_sync hF).aemeasurable

lemma marginal_step (noise : ProbabilityMeasure Z) {F : X × Z → X} (hF : Measurable F)
    (p : ProbabilityMeasure (X × X)) {pr : X × X → X} (hpr : Measurable pr)
    (hh : (pr ∘ syncMap F) = F ∘ Prod.map pr id) :
    (sync noise hF p).map hpr.aemeasurable = Dynamics.step noise hF (p.map hpr.aemeasurable) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [sync,Dynamics.step,ProbabilityMeasure.toMeasure_map,ProbabilityMeasure.toMeasure_prod,
    Measure.map_map hpr (measurable_sync hF),hh]
  rw [← Measure.map_map hF (hpr.prodMap measurable_id), ← Measure.map_prod_map _ _ hpr measurable_id]
  simp

theorem sync_couples (noise : ProbabilityMeasure Z) {F : X × Z → X} (hF : Measurable F)
    {a b : ProbabilityMeasure X} {p : ProbabilityMeasure (X × X)} (hp : p ∈ couplings a b) :
    sync noise hF p ∈ couplings (Dynamics.step noise hF a) (Dynamics.step noise hF b) := by
  constructor
  · rw [marginal_step noise hF p measurable_fst rfl, hp.1]
  · rw [marginal_step noise hF p measurable_snd rfl, hp.2]

theorem synchronous_cost (noise : ProbabilityMeasure Z) {F : X × Z → X} (hF : Measurable F)
    {r : ℝ} (h : ∀ x y, (∫ z, dist (F (x,z)) (F (y,z))^2 ∂noise) ≤ r^2 * dist x y^2)
    (p : ProbabilityMeasure (X × X)) : cost (sync noise hF p) ≤ r^2 * cost p := by
  let f := fun v : (X × X) × Z => pairCost (syncMap F v)
  have hf : Integrable f ((p : Measure (X × X)).prod noise) :=
    Integrable.of_bound (pairCost.continuous.measurable.comp (measurable_sync hF)).aestronglyMeasurable
      ‖(pairCost : X × X →ᵇ ℝ)‖ (ae_of_all _ fun v => pairCost.norm_coe_le_norm _)
  unfold cost sync
  rw [ProbabilityMeasure.toMeasure_map, integral_map (measurable_sync hF).aemeasurable
    pairCost.continuous.aestronglyMeasurable, ProbabilityMeasure.toMeasure_prod]
  change (∫ v, f v ∂((p : Measure (X × X)).prod noise)) ≤ _
  rw [integral_prod _ hf, ← integral_const_mul]
  exact integral_mono hf.integral_prod_left ((pairCost.integrable _).const_mul _) (fun v => h v.1 v.2)

theorem W₂_step (noise : ProbabilityMeasure Z) {F : X × Z → X} (hF : Measurable F)
    {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x y, (∫ z, dist (F (x,z)) (F (y,z))^2 ∂noise) ≤ r^2 * dist x y^2)
    (a b : ProbabilityMeasure X) :
    W₂ (Dynamics.step noise hF a) (Dynamics.step noise hF b) ≤ r * W₂ a b := by
  have nonneg (u v : ProbabilityMeasure X) : 0 ≤ W₂ u v := Real.sqrt_nonneg _
  apply (sq_le_sq₀ (nonneg _ _) (mul_nonneg hr (nonneg a b))).mp
  rw [mul_pow, W₂_sq,W₂_sq]
  exact (optimal_le _ _ (sync_couples noise hF (optimal_couples a b))).trans
    (synchronous_cost noise hF h (optimal a b))

theorem invariant_unique_and_geometric (noise : ProbabilityMeasure Z) {F : X × Z → X}
    (hF : Measurable F) (hc : ∀ z, Continuous (fun x => F (x,z))) {r : ℝ}
    (hr : r ∈ Ico 0 1)
    (h : ∀ x y, (∫ z, dist (F (x,z)) (F (y,z))^2 ∂noise) ≤ r^2 * dist x y^2)
    (a : ProbabilityMeasure X) :
    ∃ π : ProbabilityMeasure X, Dynamics.step noise hF π = π ∧
      (∀ b, Dynamics.step noise hF b = b → b = π) ∧
      ∀ t : ℕ, W₂ ((Dynamics.step noise hF)^[t] a) π ≤ r^t * W₂ a π := by
  obtain ⟨π, hπ⟩ := Dynamics.exists_invariant noise hF hc a
  refine ⟨π,hπ,?_,?_⟩
  · intro b hb
    have bound := W₂_step noise hF hr.1 h b π
    rw [hb,hπ] at bound
    apply W₂_separates
    apply le_antisymm _ (show 0 ≤ W₂ b π from Real.sqrt_nonneg _)
    by_contra! hpos
    nlinarith [mul_pos (sub_pos.mpr hr.2) hpos]
  · intro t
    induction t with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      have k := W₂_step noise hF hr.1 h ((Dynamics.step noise hF)^[n] a) π
      rw [hπ] at k
      exact k.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ih hr.1)

/-- A coupling with the correct marginals transports a measured score event. -/
lemma marginal_event {a b : ProbabilityMeasure X} {p : ProbabilityMeasure (X × X)}
    (hp : p ∈ couplings a b) {E : Set X} (hE : MeasurableSet E) :
    (p : Measure (X × X)).real (Prod.fst ⁻¹' E) = (a : Measure _).real E ∧
    (p : Measure (X × X)).real (Prod.snd ⁻¹' E) = (b : Measure X).real E := by
  constructor
  · rw [←hp.1]; simp only [Measure.real,ProbabilityMeasure.toMeasure_map,Measure.map_apply measurable_fst hE]
  · rw [←hp.2]; simp only [Measure.real,ProbabilityMeasure.toMeasure_map,Measure.map_apply measurable_snd hE]

theorem event_sandwich (a b : ProbabilityMeasure X) (m : X → ℝ) {L : ℝ≥0}
    (hm : LipschitzWith L m) {δ : ℝ} (hδ : 0 < δ) :
    (b : Measure X).real {x | (L:ℝ)*δ < m x} - (W₂ a b)^2/δ^2 ≤
        (a : Measure X).real {x | 0 < m x} ∧
      (a : Measure X).real {x | 0 < m x} ≤
        (b : Measure X).real {x | -(L:ℝ)*δ < m x} + (W₂ a b)^2/δ^2 := by
  let p := optimal a b
  let bad := {z : X × X | δ < dist z.1 z.2}
  have P := optimal_couples a b
  have mark : (p : Measure (X × X)).real bad ≤ (W₂ a b)^2 / δ^2 := by
    have H := mul_meas_ge_le_integral_of_nonneg (μ := (p : Measure (X × X))) (f := (pairCost : X × X → ℝ))
      (ae_of_all _ fun z => sq_nonneg _) (pairCost.integrable _) (δ^2)
    rw [W₂_sq]
    apply (le_div_iff₀ (sq_pos_of_pos hδ)).mpr
    calc
      _ ≤ (p : Measure (X × X)).real {z : X × X | δ^2 ≤ pairCost z} * δ^2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro z hz
        exact (sq_le_sq₀ hδ.le dist_nonneg).mpr (le_of_lt hz)
      _ ≤ _ := by simpa only [cost,p,mul_comm] using H
  let Xs : Set (X × X) := Prod.fst ⁻¹' {x : X | 0 < m x}
  let Ys : ℝ → Set (X × X) := fun c => Prod.snd ⁻¹' {x : X | c < m x}
  have Xeq := (marginal_event P (E := {x | 0 < m x}) (measurableSet_lt measurable_const hm.continuous.measurable)).1
  have Yeq (c : ℝ) := (marginal_event P (E := {x | c < m x}) (measurableSet_lt measurable_const hm.continuous.measurable)).2
  have dd (z : X × X) (h : z ∉ bad) : |m z.1 - m z.2| ≤ (L:ℝ)*δ :=
    (show _ ≤ (L:ℝ)*dist z.1 z.2 from by simpa [Real.dist_eq] using hm.dist_le_mul z.1 z.2).trans
      (mul_le_mul_of_nonneg_left (le_of_not_gt h) L.coe_nonneg)
  have B : Ys ((L:ℝ)*δ) ⊆ Xs ∪ bad := by
    intro z hz
    by_cases h : z ∈ bad
    · exact Or.inr h
    · left; change 0 < m z.1; change (L:ℝ)*δ < m z.2 at hz
      linarith [(abs_le.mp (dd z h)).1]
  have A : Xs ⊆ Ys (-(L:ℝ)*δ) ∪ bad := by
    intro z hz
    by_cases h : z ∈ bad
    · exact Or.inr h
    · left; change -(L:ℝ)*δ < m z.2; change 0 < m z.1 at hz
      linarith [(abs_le.mp (dd z h)).2]
  have hB := (measureReal_mono (μ := (p : Measure (X × X))) B).trans (measureReal_union_le _ _)
  have hA := (measureReal_mono (μ := (p : Measure (X × X))) A).trans (measureReal_union_le _ _)
  change (p : Measure (X × X)).real (Ys _) ≤ (p : Measure (X × X)).real Xs + _ at hB
  dsimp only [Xs,Ys] at hA hB
  rw [Yeq, Xeq] at hB
  rw [Yeq, Xeq] at hA
  exact ⟨by linarith, by linarith⟩

theorem accuracy_error (a b : ProbabilityMeasure X) (m : X → ℝ) {L : ℝ≥0}
    (hm : LipschitzWith L m) {δ : ℝ} (hδ : 0 < δ) :
    |(a : Measure X).real {x | 0 < m x} - (b : Measure X).real {x | 0 < m x}| ≤
      (b : Measure X).real {x | |m x| ≤ (L:ℝ)*δ} + (W₂ a b)^2/δ^2 := by
  have h := event_sandwich a b m hm hδ
  let c := (L:ℝ)*δ
  have hc : 0 ≤ c := mul_nonneg L.coe_nonneg hδ.le
  have inc₁ : {x | 0 < m x} ⊆ {x | c < m x} ∪ {x | |m x| ≤ c} := by
    intro x hx
    change 0 < m x at hx
    rcases lt_or_ge c (m x) with h|h
    · exact Or.inl h
    · exact Or.inr (by simp [abs_of_nonneg (le_of_lt hx),h])
  have inc₂ : {x | -c < m x} ⊆ {x | 0 < m x} ∪ {x | |m x| ≤ c} := by
    intro x hx
    rcases lt_or_ge 0 (m x) with h|h
    · exact Or.inl h
    · exact Or.inr (abs_le.mpr ⟨le_of_lt hx, h.trans hc⟩)
  have a₁ := (measureReal_mono (μ := (b : Measure X)) inc₁).trans (measureReal_union_le _ _)
  have a₂ := (measureReal_mono (μ := (b : Measure X)) inc₂).trans (measureReal_union_le _ _)
  rw [abs_le]
  simp only [c,neg_mul] at a₁ a₂ h ⊢
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Continuity of probability at a null margin boundary, for *any* shrinking
nonnegative sequence of widths, follows by bounded convergence of indicators. -/
theorem small_ball_tends_zero (b : ProbabilityMeasure X) (m : X → ℝ) (hm : Measurable m)
    (hb : (b : Measure X) {x | m x = 0} = 0) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n => (b : Measure X).real {x | |m x| ≤ u n}) atTop (𝓝 0) := by
  let S (n : ℕ) := {x | |m x| ≤ u n}
  have hs n : MeasurableSet (S n) := measurableSet_le (continuous_abs.measurable.comp hm) measurable_const
  let f (n : ℕ) := (S n).indicator (fun _ : X => (1:ℝ))
  have hlim : ∀ᵐ x ∂(b : Measure X), Tendsto (fun n => f n x) atTop (𝓝 0) := by
    have hn : ∀ᵐ x ∂(b : Measure X), m x ≠ 0 := by simpa [ae_iff] using hb
    filter_upwards [hn] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hu.eventually_lt_const (abs_pos.mpr hx)] with n hn
    exact (Set.indicator_of_notMem (show x ∉ S n from not_le.mpr hn) _).symm
  have hh := tendsto_integral_of_dominated_convergence (μ := (b : Measure X)) (F := f)
    (f := fun _ => (0:ℝ)) (fun _ => (1:ℝ))
    (fun n => (measurable_const.indicator (hs n)).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ fun x => by
      classical
      by_cases h : x ∈ S n <;> simp [f,Set.indicator,h])
    hlim
  simp only [integral_zero] at hh
  apply hh.congr
  intro n
  rw [show f n = (S n).indicator (fun _ : X => (1:ℝ)) from rfl,integral_indicator (hs n),setIntegral_const]
  simp [S]

theorem accuracy_limit_of_geometric (a : ℕ → ProbabilityMeasure X) (b : ProbabilityMeasure X)
    (m : X → ℝ) {L : ℝ≥0} (hm : LipschitzWith L m)
    (hb : (b : Measure X) {x | m x = 0} = 0) {r D : ℝ} (hr : r ∈ Ico 0 1) (hD : 0 ≤ D)
    (h : ∀ n, W₂ (a n) b ≤ r^n * D) :
    Tendsto (fun n => (a n : Measure X).real {x | 0 < m x}) atTop
      (𝓝 ((b : Measure X).real {x | 0 < m x})) := by
  let q := (1+r)/2
  have hq : 0 < q := by dsimp [q]; linarith [hr.1]
  have hq1 : q < 1 := by dsimp [q]; linarith [hr.2]
  have hrq : 0 ≤ r/q := div_nonneg hr.1 hq.le
  have hrq1 : r/q < 1 := (div_lt_one hq).mpr (by dsimp [q]; linarith [hr.2])
  have hu : Tendsto (fun n : ℕ => (L:ℝ)*q^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).const_mul (L:ℝ)
  have hmass := small_ball_tends_zero b m hm.continuous.measurable hb hu
  have herr : Tendsto (fun n : ℕ => ((r/q)^n * D)^2) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hrq hrq1).mul_const D).pow 2
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ (show Tendsto _ _ (𝓝 0) from by simpa using hmass.add herr)
  intro n
  rw [Real.dist_eq]
  apply (accuracy_error (a n) b m hm (pow_pos hq n)).trans
  apply add_le_add_right
  rw [← div_pow]
  apply (sq_le_sq₀ (div_nonneg (Real.sqrt_nonneg _) (pow_pos hq n).le) (by positivity)).mpr
  rw [div_le_iff₀ (pow_pos hq n)]
  calc
    W₂ (a n) b ≤ r^n * D := h n
    _ = _ := by rw [div_pow]; field_simp

/-- Balancing the small-ball term and the squared transport error gives
the manuscript exponent. The estimate on boundary mass is local at zero. -/
theorem accuracy_geometric_rate (a : ℕ → ProbabilityMeasure X) (b : ProbabilityMeasure X)
    (m : X → ℝ) {L : ℝ≥0} (hm : LipschitzWith L m) {r α A D : ℝ}
    (hr : r ∈ Ioo 0 1) (hα : 0 < α) (hD : 0 ≤ D)
    (h : ∀ n, W₂ (a n) b ≤ r^n * D)
    (hs : ∀ᶠ u in 𝓝[>] (0:ℝ), (b : Measure X).real {x | |m x| ≤ u} ≤ A*u^α) :
    (fun n => (a n : Measure X).real {x | 0 < m x} - (b : Measure X).real {x | 0 < m x})
      =O[atTop] (fun n : ℕ => r ^ ((2*α*n)/(α+2))) := by
  let q := r ^ (2/(α+2))
  let l := (L:ℝ) + 1
  have hl : 0 < l := by dsimp [l]; positivity
  have hq : 0 < q := Real.rpow_pos_of_pos hr.1 _
  have hq1 : q < 1 := Real.rpow_lt_one hr.1.le hr.2 (by positivity)
  have lim : Tendsto (fun n : ℕ => l*q^n) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq1).const_mul l,
      Eventually.of_forall (fun n => mul_pos hl (pow_pos hq n))⟩
  apply Asymptotics.IsBigO.of_bound (A*l^α + D^2)
  filter_upwards [lim.eventually hs] with n hn
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hr.1.le _)]
  apply (accuracy_error (a n) b m hm (pow_pos hq n)).trans
  have hmle : (b : Measure X).real {x | |m x| ≤ (L:ℝ)*q^n} ≤
      (b : Measure X).real {x | |m x| ≤ l*q^n} := measureReal_mono fun x hx =>
    hx.trans (mul_le_mul_of_nonneg_right (by dsimp [l]; linarith) (pow_nonneg hq.le n))
  have scaled : (q^n)^α = r ^ ((2*α*n)/(α+2)) := by
    dsimp [q]
    rw [←Real.rpow_natCast, ←Real.rpow_mul hr.1.le, ←Real.rpow_mul hr.1.le]
    congr 1; ring
  have ratio : (r^n)^2/(q^n)^2 = r ^ ((2*α*n)/(α+2)) := by
    dsimp [q]
    rw [←Real.rpow_natCast r n, ← Real.rpow_natCast (r ^ (2/(α+2))) n,
      ← Real.rpow_mul hr.1.le, ←Real.rpow_natCast (r^(n:ℝ)) 2,
      ←Real.rpow_natCast (r^(2/(α+2)*(n:ℝ))) 2, ←Real.rpow_mul hr.1.le,
      ←Real.rpow_mul hr.1.le, ←Real.rpow_sub hr.1]
    congr 1
    push_cast
    field_simp
    ring
  have upper : (W₂ (a n) b)^2 / (q^n)^2 ≤ ((r^n)^2 / (q^n)^2)*D^2 := by
    rw [div_mul_eq_mul_div, ←mul_pow]
    exact div_le_div_of_nonneg_right ((sq_le_sq₀ (Real.sqrt_nonneg _)
      (mul_nonneg (pow_nonneg hr.1.le _) hD)).mpr (h n)) (sq_nonneg _)
  rw [ratio] at upper
  rw [Real.mul_rpow hl.le (pow_nonneg hq.le n), scaled] at hn
  linarith only [hmle.trans hn,upper]

/-- Positive finite-time margins can persist while the unique limiting state
has margin zero. The same halving map fixes zero and contracts every pair. -/
theorem boundary_atom_example :
    (∀ x y : ℝ, dist (x/2) (y/2) = dist x y/2) ∧
    (∀ n : ℕ, ((fun x : ℝ => x/2)^[n]) 1 = (1/2:ℝ)^n ∧
      0 < ((fun x : ℝ => x/2)^[n]) 1) ∧
    (fun x : ℝ => x/2) 0 = 0 ∧ ¬ (0 < (0:ℝ)) ∧
    Tendsto (fun n : ℕ => ((fun x : ℝ => x/2)^[n]) 1) atTop (𝓝 0) := by
  have he (n : ℕ) : ((fun x : ℝ => x/2)^[n]) 1 = (1/2:ℝ)^n := by
    induction n with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply',ih,pow_succ]; ring
  refine ⟨?_, fun n => ⟨he n, he n ▸ pow_pos (by norm_num) _⟩, by norm_num, by norm_num, ?_⟩
  · intro x y
    rw [Real.dist_eq,Real.dist_eq,← sub_div,abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ))]
  · simpa only [he] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)

end CoRe.Transport
