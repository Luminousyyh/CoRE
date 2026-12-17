import CoRe.Episodic
import CoRe.WTA

open MeasureTheory Finset Set Filter ProbabilityTheory
open scoped BigOperators Topology ENNReal

noncomputable section
namespace CoRe.Policy

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]

/-- Ticks use indices 0,...,T−1. -/
def alive (T : Ω → ℕ) (t : ℕ) := {w | t < T w}

def episodeLength {B : ℕ} (T : Ω → ℕ) (v : Fin B → Ω) : ℕ :=
  univ.sup fun i => T (v i)

theorem alive_measurable (T : Ω → ℕ) (hT : Measurable T) (t : ℕ) :
    MeasurableSet (alive T t) := measurableSet_lt measurable_const hT

theorem episode_measurable {B : ℕ} (T : Ω → ℕ) (hT : Measurable T) :
    Measurable (episodeLength (B := B) T) := by
  unfold episodeLength
  fun_prop

theorem episode_survival {B : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → ℕ)
    (hT : Measurable T) (t : ℕ) :
    (Measure.pi (fun _ : Fin B => μ)).real (alive (episodeLength T) t) =
      Occupation.activeProbability B (μ.real (alive T t)) := by
  have hS := alive_measurable T hT t
  have compl : (alive (episodeLength (B := B) T) t)ᶜ = Set.univ.pi (fun _ => (alive T t)ᶜ) := by
    ext v
    change (¬ t < univ.sup (fun i => T (v i))) ↔ ∀ i ∈ Set.univ, ¬ t < T (v i)
    simp
  have hsum := probReal_compl_eq_one_sub (μ := Measure.pi (fun _ : Fin B => μ))
    (alive_measurable _ (episode_measurable T hT) t)
  rw [compl] at hsum
  have prodp : (Measure.pi (fun _ : Fin B => μ)).real
      (Set.univ.pi (fun _ => (alive T t)ᶜ)) = (1 - μ.real (alive T t))^B := by
    rw [←probReal_compl_eq_one_sub hS]
    simp [Measure.real,Measure.pi_pi]
  rw [prodp] at hsum
  dsimp [Occupation.activeProbability]
  linarith

theorem sum_until {E : Type*} [AddCommMonoid E] (g : ℕ → E) {T H : ℕ} (h : T ≤ H) :
    ∑ t ∈ range T, g t = ∑ t ∈ range H, (if t < T then g t else 0) := by
  classical
  rw [←sum_filter]
  have he : (range H).filter (fun t => t < T) = range T := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [he]

theorem mean_length (μ : Measure Ω) [IsFiniteMeasure μ] (T : Ω → ℕ)
    {H : ℕ} (hT : Measurable T) (hH : ∀ w, T w ≤ H) :
    (∫ w, (T w:ℝ) ∂μ) = ∑ t ∈ range H, μ.real (alive T t) := by
  classical
  have eq (w : Ω) : (T w:ℝ) =
      ∑ t ∈ range H, (alive T t).indicator (fun _ => (1:ℝ)) w := by
    change (T w:ℝ) = ∑ t ∈ range H, (if w ∈ alive T t then (1:ℝ) else 0)
    convert (sum_until (fun _ => (1:ℝ)) (hH w)) using 1
    · simp
    · apply sum_congr rfl
      intro t _
      split_ifs <;> simp_all [alive]
  simp_rw [eq]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro t ht
    exact integral_indicator_one (alive_measurable T hT t)
  · exact fun t _ => (integrable_const _).indicator (alive_measurable T hT t)

theorem episode_mean_length {B H : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → ℕ)
    (hT : Measurable T) (hH : ∀ w, T w ≤ H) :
    (∫ v, (episodeLength T v:ℝ) ∂Measure.pi (fun _ : Fin B => μ)) =
      ∑ t ∈ range H, Occupation.activeProbability B (μ.real (alive T t)) := by
  rw [mean_length _ _ (episode_measurable T hT) (fun v => Finset.sup_le fun i _ => hH (v i))]
  exact sum_congr rfl fun t _ => episode_survival μ T hT t

/-- Exact number of processed rows in a complete episode: each row contributes
once for every tick before its own stopping time. -/
theorem processed_in_episode {B : ℕ} (T : Ω → ℕ) (v : Fin B → Ω) :
    (∑ t ∈ range (episodeLength T v), ((Episodic.activeRows (alive T t) v).card : ℝ)) =
      ∑ i, (T (v i):ℝ) := by
  classical
  have tick (t : ℕ) : ((Episodic.activeRows (alive T t) v).card : ℝ) =
      ∑ i : Fin B, (if t < T (v i) then (1:ℝ) else 0) := by
    calc
      _ = ∑ _i ∈ Episodic.activeRows (alive T t) v, (1:ℝ) := by simp
      _ = _ := by
        unfold Episodic.activeRows
        rw [sum_filter]
        exact sum_congr rfl fun i _ => by by_cases h : t < T (v i) <;> simp [alive,h]
  simp_rw [tick]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have h : T (v i) ≤ episodeLength T v := Finset.le_sup (f := fun j => T (v j)) (mem_univ i)
  simpa using (sum_until (fun _ => (1:ℝ)) h).symm

theorem mean_processed_in_episode {B : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → ℕ) (hT : Measurable T) (hi : Integrable (fun w => (T w:ℝ)) μ) :
    (∫ v, ∑ t ∈ range (episodeLength T v), ((Episodic.activeRows (alive T t) v).card : ℝ)
      ∂Measure.pi (fun _ : Fin B => μ)) = B * ∫ w, (T w:ℝ) ∂μ := by
  simp_rw [processed_in_episode]
  rw [integral_finsetSum]
  · have eq (i : Fin B) : (∫ v, (T (v i):ℝ) ∂Measure.pi (fun _ : Fin B => μ)) =
        ∫ w, (T w:ℝ) ∂μ := integral_comp_eval (μ := fun _ : Fin B => μ) (i := i)
          (show Measurable (fun w => (T w:ℝ)) by fun_prop).aestronglyMeasurable
    simp [eq]
  · exact fun i _ => integrable_comp_eval (μ := fun _ : Fin B => μ) (i := i) hi

/-- An indicator for a puzzle stratum integrates to its exact joint
survival mass. Multiplication by its active-set factor avoids dividing by
zero at unattained ticks. -/
theorem puzzle_occupation {B : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {P S : Set Ω} (hP : MeasurableSet P) (hS : MeasurableSet S) :
    (∫ w in S, P.indicator (fun _ => (1:ℝ)) w ∂μ) = μ.real P * (μ.real (P ∩ S)/μ.real P) ∧
    (∫ v, Episodic.rowAverage S (P.indicator (fun _ => (1:ℝ))) v ∂Measure.pi (fun _ : Fin B => μ)) =
      μ.real P * (μ.real (P ∩ S)/μ.real P) * Occupation.batchFactor B (μ.real S) := by
  have raw : (∫ w in S, P.indicator (fun _ => (1:ℝ)) w ∂μ) = μ.real (P ∩ S) := by
    rw [integral_indicator hP,Measure.restrict_restrict hP]
    simp
  have split : μ.real P * (μ.real (P ∩ S)/μ.real P) = μ.real (P ∩ S) := by
    by_cases h : μ.real P = 0
    · have hz := measureReal_mono (μ := μ) (inter_subset_left (s := P) (t := S))
      rw [h] at hz
      simp [h,le_antisymm hz measureReal_nonneg]
    · field_simp
  refine ⟨raw.trans split.symm,?_⟩
  rw [Episodic.active_average μ S hS _ (measurable_const.indicator hP)
    (((integrable_const _).indicator hP).integrableOn), raw,split,Fintype.card_fin,Occupation.activeProbability_factor]
  by_cases h : μ.real S = 0
  · have hz := measureReal_mono (μ := μ) (inter_subset_right (s := P) (t := S))
    rw [h] at hz
    simp [h,le_antisymm hz measureReal_nonneg]
  · field_simp


theorem stopped_sum_eq {E : Type*} [AddCommMonoid E] (T : Ω → ℕ) {H : ℕ}
    (hH : ∀ w, T w ≤ H) (f : ℕ → Ω → E) (w : Ω) :
    ∑ t ∈ range (T w), f t w = ∑ t ∈ range H, (alive T t).indicator (f t) w := by
  classical
  rw [sum_until (fun t => f t w) (hH w)]
  apply sum_congr rfl
  intro t _
  by_cases h : t < T w <;> simp [Set.indicator,alive,h]

/-- A measurable stopped sum with only integrability *on the surviving rows*.
This provides the absolute cycle integrability used by the renewal law. -/
theorem stopped_sum_regular (μ : Measure Ω) (T : Ω → ℕ) {H : ℕ}
    (hT : Measurable T) (hH : ∀ w, T w ≤ H) (f : ℕ → Ω → ℝ)
    (hm : ∀ t, Measurable (f t)) (hi : ∀ t < H, IntegrableOn (f t) (alive T t) μ) :
    Measurable (fun w => ∑ t ∈ range (T w), f t w) ∧
    Integrable (fun w => ∑ t ∈ range (T w), f t w) μ := by
  simp_rw [stopped_sum_eq T hH f]
  constructor
  · exact Finset.measurable_sum _ fun t _ => (hm t).indicator (alive_measurable T hT t)
  · exact integrable_finsetSum _ fun t ht => (integrable_indicator_iff (alive_measurable T hT t)).2 (hi t (mem_range.mp ht))

def scheduleMean (μ : Measure Ω) (T : Ω → ℕ) (f : ℕ → Ω → ℝ) (H : ℕ) :=
  (∑ t ∈ range H, ∫ w in alive T t, f t w ∂μ) / (∫ w, (T w:ℝ) ∂μ)

/-- Physical-time law for actual iid cycles with the given law, measurable
bounded lengths, and an integrable statistic on each surviving stratum. -/
theorem row_renewal {μ : Measure Z} [IsProbabilityMeasure μ] (ν : Measure Ω)
    (X : ℕ → Z → Ω) (law : ∀ i, MeasurePreserving (X i) μ ν)
    (ind : ∀ ⦃i j⦄, i ≠ j → IndepFun (X i) (X j) μ)
    (T : Ω → ℕ) {H : ℕ} (hT : Measurable T) (hn : ∀ w, 1 ≤ T w) (hH : ∀ w, T w ≤ H)
    (f : ℕ → Ω → ℝ) (hm : ∀ t, Measurable (f t))
    (hi : ∀ t < H, IntegrableOn (f t) (alive T t) ν) :
    ∀ᵐ z ∂μ, Tendsto (fun u : ℕ => (Occupation.started (fun i => T (X i z)) u : ℝ)/u) atTop
      (𝓝 (1 / ∫ w, (T w:ℝ) ∂ν)) ∧
      Tendsto (fun u : ℕ => Occupation.physicalSum (fun i => T (X i z)) (fun i t => f t (X i z)) u / u)
        atTop (𝓝 (scheduleMean ν T f H)) := by
  have : IsProbabilityMeasure ν := (law 0).map_eq ▸ Measure.isProbabilityMeasure_map (law 0).measurable.aemeasurable
  have d i : IdentDistrib (X i) (X 0) μ μ := ⟨(law i).measurable.aemeasurable,
    (law 0).measurable.aemeasurable,(law i).map_eq.trans (law 0).map_eq.symm⟩
  have ml : Measurable (fun w => (T w:ℝ)) := by fun_prop
  have il : Integrable (fun w => (T w:ℝ)) ν := Integrable.of_bound ml.aestronglyMeasurable H
    (by filter_upwards with w; simpa using (hH w))
  have part (g : ℕ → Ω → ℝ) (gm : ∀ t, Measurable (g t))
      (gi : ∀ t < H, IntegrableOn (g t) (alive T t) ν) :
      Measurable (Occupation.rewardPart T (fun w t => g t w)) ∧
      Integrable (Occupation.rewardPart T (fun w t => g t w)) ν := by
    apply stopped_sum_regular ν T hT hH (fun t w => max (g t w) 0)
    · exact fun t => (gm t).max measurable_const
    · intro t ht
      exact (gi t ht).sup (integrable_zero _ _ _)
  have rp := part f hm hi
  have rn := part (fun t w => -f t w) (fun t => (hm t).neg) (fun t ht => (hi t ht).neg)
  have h := Occupation.renewal_reward_ae X ind d T hn hH (fun w t => f t w) ml
    ((law 0).integrable_comp_of_integrable il) rp.1 rn.1
    ((law 0).integrable_comp_of_integrable rp.2) ((law 0).integrable_comp_of_integrable rn.2)
  have repl {g : Ω → ℝ} (gm : Measurable g) : (∫ z, g (X 0 z) ∂μ) = ∫ w, g w ∂ν := by
    rw [←(law 0).map_eq,integral_map (law 0).measurable.aemeasurable gm.aestronglyMeasurable]
  have m := stopped_sum_regular ν T hT hH f hm hi
  have cyc : (∫ z, ∑ t ∈ range (T (X 0 z)), f t (X 0 z) ∂μ) =
        ∑ t ∈ range H, ∫ w in alive T t, f t w ∂ν := by
    rw [repl m.1]
    simp_rw [stopped_sum_eq T hH f]
    rw [integral_finsetSum]
    · exact sum_congr rfl fun t _ => integral_indicator (alive_measurable T hT t)
    · exact fun t ht => (integrable_indicator_iff (alive_measurable T hT t)).2 (hi t (mem_range.mp ht))
  filter_upwards [h] with z hz
  rw [repl ml,cyc] at hz
  exact ⟨Occupation.started_rate hz.1,hz.2⟩

/-- Finite-dimensional vector occupation, with a common almost-sure event
for every coordinate. Each observation is a vector on the same sampled path. -/
theorem vector_row_renewal {μ : Measure Z} [IsProbabilityMeasure μ] (ν : Measure Ω)
    (X : ℕ → Z → Ω) (law : ∀ i, MeasurePreserving (X i) μ ν)
    (ind : ∀ ⦃i j⦄, i ≠ j → IndepFun (X i) (X j) μ)
    (T : Ω → ℕ) {H d : ℕ} (hT : Measurable T) (hn : ∀ w, 1 ≤ T w) (hH : ∀ w, T w ≤ H)
    (f : ℕ → Ω → Fin d → ℝ) (hm : ∀ t j, Measurable (fun w => f t w j))
    (hi : ∀ t < H, ∀ j, IntegrableOn (fun w => f t w j) (alive T t) ν) :
    ∀ᵐ z ∂μ, Tendsto (fun u : ℕ => fun j => Occupation.physicalSum
      (fun i => T (X i z)) (fun i t => f t (X i z) j) u / u) atTop
      (𝓝 (fun j => scheduleMean ν T (fun t w => f t w j) H)) := by
  have h (j : Fin d) := row_renewal ν X law ind T hT hn hH (fun t w => f t w j)
    (fun t => hm t j) (fun t ht => hi t ht j)
  filter_upwards [ae_all_iff.mpr h] with z hz
  exact tendsto_pi_nhds.mpr (fun j => (hz j).2)


/-- The random active-row denominator is explicit in the measurable
realization of an episode update. -/
theorem row_average_formula {B : ℕ} (S : Set Ω) (f : Ω → ℝ) (v : Fin B → Ω) :
    Episodic.rowAverage S f v = (∑ i, S.indicator f (v i)) /
      (∑ i, S.indicator (fun _ => (1:ℝ)) (v i)) := by
  classical
  have num : (∑ i ∈ Episodic.activeRows S v, f (v i)) = ∑ i, S.indicator f (v i) := by
    unfold Episodic.activeRows
    rw [sum_filter]
    exact sum_congr rfl fun i _ => by by_cases h : v i ∈ S <;> simp [Set.indicator,h]
  have den : ((Episodic.activeRows S v).card : ℝ) = ∑ i, S.indicator (fun _ => (1:ℝ)) (v i) := by
    have h : (∑ _i ∈ Episodic.activeRows S v, (1:ℝ)) = ∑ i, S.indicator (fun _ => (1:ℝ)) (v i) := by
      unfold Episodic.activeRows
      rw [sum_filter]
      exact sum_congr rfl fun i _ => by by_cases h : v i ∈ S <;> simp [Set.indicator,h]
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using h
  exact congrArg₂ (· / ·) num den

theorem row_average_regular {B : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    {S : Set Ω} (hS : MeasurableSet S) (f : Ω → ℝ) (hm : Measurable f) (hi : IntegrableOn f S μ) :
    Measurable (Episodic.rowAverage (ι := Fin B) S f) ∧
    Integrable (Episodic.rowAverage S f) (Measure.pi (fun _ : Fin B => μ)) := by
  classical
  have meas : Measurable (Episodic.rowAverage (ι := Fin B) S f) := by
    simp_rw [funext (row_average_formula (B := B) S f)]
    apply Measurable.div
    · exact Finset.measurable_sum _ fun i _ => (hm.indicator hS).comp (measurable_pi_apply i)
    · exact Finset.measurable_sum _ fun i _ => (measurable_const.indicator hS).comp (measurable_pi_apply i)
  refine ⟨meas,?_⟩
  let G (v : Fin B → Ω) := ∑ i, S.indicator f (v i)
  have good : Integrable G (Measure.pi (fun _ : Fin B => μ)) := integrable_finsetSum _ fun i _ =>
    integrable_comp_eval (μ := fun _ : Fin B => μ) (i := i) ((integrable_indicator_iff hS).2 hi)
  apply good.norm.mono' meas.aestronglyMeasurable
  filter_upwards with v
  rw [row_average_formula,norm_div]
  have den : (∑ i, S.indicator (fun _ => (1:ℝ)) (v i)) = ((Episodic.activeRows S v).card : ℝ) := by
    have h : (∑ i, S.indicator (fun _ => (1:ℝ)) (v i)) =
        ∑ _i ∈ Episodic.activeRows S v, (1:ℝ) := by
      unfold Episodic.activeRows
      rw [sum_filter]
      exact sum_congr rfl fun i _ => by by_cases hh : v i ∈ S <;> simp [hh,Set.indicator]
    simpa using h
  rw [den,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  by_cases hz : (Episodic.activeRows S v).card = 0
  · simp [hz]
  · exact div_le_self (norm_nonneg _) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz)

/-- Summing the actual episode averages up to the row maximum gives exactly
the paper's active-probability weights, even at strata of zero survival. -/
theorem episodic_mean {B H : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → ℕ) (hT : Measurable T) (f : ℕ → Ω → ℝ) (hm : ∀ t, Measurable (f t))
    (hi : ∀ t < H, IntegrableOn (f t) (alive T t) μ) :
    scheduleMean (Measure.pi (fun _ : Fin B => μ)) (episodeLength T)
        (fun t => Episodic.rowAverage (alive T t) (f t)) H =
      (∑ t ∈ range H, Occupation.activeProbability B (μ.real (alive T t)) *
        ((∫ w in alive T t, f t w ∂μ) / μ.real (alive T t))) /
          (∫ v, (episodeLength T v:ℝ) ∂Measure.pi (fun _ : Fin B => μ)) := by
  classical
  unfold scheduleMean
  congr 1
  apply sum_congr rfl
  intro t ht
  have h := Episodic.active_average (ι := Fin B) μ (alive T t) (alive_measurable T hT t) (f t) (hm t) (hi t (mem_range.mp ht))
  rw [Fintype.card_fin] at h
  rw [←h]
  · rw [←integral_indicator (alive_measurable _ (episode_measurable T hT) t)]
    apply integral_congr_ae
    filter_upwards with v
    by_cases hv : v ∈ alive (episodeLength T) t
    · exact Set.indicator_of_mem hv _
    · have no : Episodic.activeRows (alive T t) v = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro i hh
        have hs : t < T (v i) := (mem_filter.mp hh).2
        exact hv (hs.trans_le (Finset.le_sup (f := fun j => T (v j)) (mem_univ i)))
      simp [Set.indicator_of_notMem hv,Episodic.rowAverage,no]

/-- Per-tick refill weights expressed as conditional expectations on the
surviving population, with the zero-mass extension. -/
theorem refill_mean {H : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → ℕ) (hT : Measurable T) (f : ℕ → Ω → ℝ) :
    scheduleMean μ T f H = (∑ t ∈ range H, μ.real (alive T t) *
      ((∫ w in alive T t, f t w ∂μ) / μ.real (alive T t))) / ∫ w, (T w:ℝ) ∂μ := by
  unfold scheduleMean
  congr 1
  apply sum_congr rfl
  intro t _
  by_cases h : μ.real (alive T t) = 0
  · have z := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h
    simp [h,Measure.restrict_eq_zero.mpr z]
  · field_simp


/-- The episodic limit uses the maximum duration of the sampled iid rows and
the row-average update for the very same episode. -/
theorem episodic_renewal {μ : Measure Z} [IsProbabilityMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {b H : ℕ} (X : ℕ → Z → Fin (b+1) → Ω)
    (law : ∀ i, MeasurePreserving (X i) μ (Measure.pi (fun _ : Fin (b+1) => ν)))
    (ind : ∀ ⦃i j⦄, i ≠ j → IndepFun (X i) (X j) μ)
    (T : Ω → ℕ) (hT : Measurable T) (hn : ∀ w, 1 ≤ T w) (hH : ∀ w, T w ≤ H)
    (f : ℕ → Ω → ℝ) (hm : ∀ t, Measurable (f t)) (hi : ∀ t < H, IntegrableOn (f t) (alive T t) ν) :
    ∀ᵐ z ∂μ,
      Tendsto (fun u : ℕ => (b+1:ℝ) * (Occupation.started (fun i => episodeLength T (X i z)) u : ℝ)/u)
        atTop (𝓝 ((b+1:ℝ) / (∑ t ∈ range H, Occupation.activeProbability (b+1) (ν.real (alive T t))))) ∧
      Tendsto (fun u : ℕ => Occupation.physicalSum (fun i => episodeLength T (X i z))
        (fun i t => Episodic.rowAverage (alive T t) (f t) (X i z)) u / u) atTop
        (𝓝 ((∑ t ∈ range H, Occupation.activeProbability (b+1) (ν.real (alive T t)) *
          ((∫ w in alive T t, f t w ∂ν)/ν.real (alive T t))) /
            ∑ t ∈ range H, Occupation.activeProbability (b+1) (ν.real (alive T t)))) := by
  let P := Measure.pi (fun _ : Fin (b+1) => ν)
  have pos (v : Fin (b+1) → Ω) : 1 ≤ episodeLength T v :=
    (hn (v 0)).trans (Finset.le_sup (f := fun j => T (v j)) (mem_univ 0))
  have bound (v : Fin (b+1) → Ω) : episodeLength T v ≤ H := Finset.sup_le fun i _ => hH (v i)
  have reg (t : ℕ) (ht : t < H) := row_average_regular (B := b+1) ν (alive_measurable T hT t) (f t) (hm t) (hi t ht)
  have m (t : ℕ) : Measurable (Episodic.rowAverage (ι := Fin (b+1)) (alive T t) (f t)) := by
    rw [funext (row_average_formula (B := b+1) (alive T t) (f t))]
    apply Measurable.div
    · exact Finset.measurable_sum _ fun i _ => ((hm t).indicator (alive_measurable T hT t)).comp (measurable_pi_apply i)
    · exact Finset.measurable_sum _ fun i _ => (measurable_const.indicator (alive_measurable T hT t)).comp (measurable_pi_apply i)
  have h := row_renewal P X law ind (episodeLength T) (episode_measurable T hT) pos bound
    (fun t => Episodic.rowAverage (alive T t) (f t)) m (fun t ht => (reg t ht).2.integrableOn)
  filter_upwards [h] with z hz
  have lim := hz.1.const_mul (b+1:ℝ)
  dsimp [P] at lim hz
  rw [episodic_mean ν T hT f hm hi,episode_mean_length ν T hT hH] at hz
  rw [episode_mean_length ν T hT hH] at lim
  exact ⟨by simpa only [mul_one_div,mul_div_assoc] using lim,hz.2⟩

/-- Total processing across all active rows, with partial final episodes in the
physical clock. The reward per episode is bounded by B H. -/
theorem processed_rate {μ : Measure Z} [IsProbabilityMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {b H : ℕ} (X : ℕ → Z → Fin (b+1) → Ω)
    (law : ∀ i, MeasurePreserving (X i) μ (Measure.pi (fun _ : Fin (b+1) => ν)))
    (ind : ∀ ⦃i j⦄, i ≠ j → IndepFun (X i) (X j) μ)
    (T : Ω → ℕ) (hT : Measurable T) (hn : ∀ w, 1 ≤ T w) (hH : ∀ w, T w ≤ H) :
    ∀ᵐ z ∂μ, Tendsto (fun u : ℕ => Occupation.physicalSum (fun i => episodeLength T (X i z))
      (fun i t => ((Episodic.activeRows (alive T t) (X i z)).card:ℝ)) u / u) atTop
      (𝓝 (((b+1:ℝ) * ∫ w, (T w:ℝ) ∂ν) / ∫ v, (episodeLength T v:ℝ) ∂Measure.pi (fun _ : Fin (b+1) => ν))) := by
  let P := Measure.pi (fun _ : Fin (b+1) => ν)
  let f (t : ℕ) (v : Fin (b+1) → Ω) := ((Episodic.activeRows (alive T t) v).card:ℝ)
  have m (t : ℕ) : Measurable (f t) := by
    have eq (v : Fin (b+1) → Ω) : f t v = ∑ i, (alive T t).indicator (fun _ => (1:ℝ)) (v i) := by
      change ((Episodic.activeRows _ _).card:ℝ) = _
      calc
        _ = ∑ _i ∈ Episodic.activeRows (alive T t) v, (1:ℝ) := by simp
        _ = _ := by
          unfold Episodic.activeRows; rw [sum_filter]
          exact sum_congr rfl fun i _ => by by_cases h : v i ∈ alive T t <;> simp [Set.indicator,h]
    rw [funext eq]
    exact Finset.measurable_sum _ fun i _ =>
      (measurable_const.indicator (alive_measurable T hT t)).comp (measurable_pi_apply i)
  have int (t : ℕ) : Integrable (f t) P := by
    apply Integrable.of_bound (m t).aestronglyMeasurable (b+1:ℝ)
    filter_upwards with v
    change ‖((Episodic.activeRows _ _).card:ℝ)‖ ≤ _
    simp only [Real.norm_natCast]
    exact_mod_cast (Finset.card_le_univ (Episodic.activeRows (alive T t) v) |>.trans (le_of_eq (Fintype.card_fin _)))
  have pos (v : Fin (b+1) → Ω) : 1 ≤ episodeLength T v :=
    (hn (v 0)).trans (Finset.le_sup (f := fun j => T (v j)) (mem_univ 0))
  have bound (v : Fin (b+1) → Ω) : episodeLength T v ≤ H := Finset.sup_le fun i _ => hH (v i)
  have h := row_renewal P X law ind (episodeLength T) (episode_measurable T hT) pos bound f m (fun t _ => (int t).integrableOn)
  have hL : Integrable (fun w => (T w:ℝ)) ν := Integrable.of_bound (by fun_prop) H
    (by filter_upwards with w; simpa using (hH w))
  have mean := mean_processed_in_episode (B := b+1) ν T hT hL
  have eq : scheduleMean P (episodeLength T) f H =
      (((b+1:ℝ) * ∫ w, (T w:ℝ) ∂ν) / ∫ v, (episodeLength T v:ℝ) ∂P) := by
    unfold scheduleMean
    have eq' : (∫ v, ∑ t ∈ range (episodeLength T v), f t v ∂P) =
        ∑ t ∈ range H, ∫ v in alive (episodeLength T) t, f t v ∂P := by
      simp_rw [stopped_sum_eq (episodeLength T) bound f]
      rw [integral_finsetSum]
      · exact sum_congr rfl fun t _ => integral_indicator (alive_measurable _ (episode_measurable T hT) t)
      · exact fun t _ => (int t).indicator (alive_measurable _ (episode_measurable T hT) t)
    rw [←eq']
    congr 1
    simpa [f,P] using mean
  exact h.mono (fun z hz => eq ▸ hz.2)


/-- Refill updates average over every slot. Independence is needed between
successive cycles of one slot, not between different slots. -/
theorem refill_batch {μ : Measure Z} [IsProbabilityMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {b H d : ℕ} (X : Fin (b+1) → ℕ → Z → Ω)
    (law : ∀ j i, MeasurePreserving (X j i) μ ν)
    (ind : ∀ j, ∀ ⦃i k⦄, i ≠ k → IndepFun (X j i) (X j k) μ)
    (T : Ω → ℕ) (hT : Measurable T) (hn : ∀ w, 1 ≤ T w) (hH : ∀ w, T w ≤ H)
    (f : ℕ → Ω → Fin d → ℝ) (hm : ∀ t j, Measurable (fun w => f t w j))
    (hi : ∀ t < H, ∀ j, IntegrableOn (fun w => f t w j) (alive T t) ν) :
    ∀ᵐ z ∂μ,
      Tendsto (fun u : ℕ => (∑ j, (Occupation.started (fun i => T (X j i z)) u : ℝ)) / u) atTop
        (𝓝 ((b+1:ℝ) / ∫ w, (T w:ℝ) ∂ν)) ∧
      Tendsto (fun u : ℕ => fun k => (∑ j, Occupation.physicalSum (fun i => T (X j i z))
        (fun i t => f t (X j i z) k) u / u) / (b+1:ℝ)) atTop
        (𝓝 (fun k => scheduleMean ν T (fun t w => f t w k) H)) := by
  have start (j : Fin (b+1)) := row_renewal ν (X j) (law j) (ind j) T hT hn hH
    (fun _ _ => (0:ℝ)) (fun _ => measurable_const) (fun _ _ => integrable_const 0)
  have vec j := vector_row_renewal ν (X j) (law j) (ind j) T hT hn hH f hm hi
  filter_upwards [ae_all_iff.mpr start,ae_all_iff.mpr vec] with z st ve
  constructor
  · have h := tendsto_finsetSum (univ : Finset (Fin (b+1))) (fun j _ => (st j).1)
    simpa only [←sum_div,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add_one,mul_one_div,mul_one] using h
  · apply tendsto_pi_nhds.mpr
    intro k
    have h := (tendsto_finsetSum (univ : Finset (Fin (b+1)))
      (fun j _ => (tendsto_pi_nhds.mp (ve j)) k)).div_const (b+1:ℝ)
    simpa [Nat.cast_add_one,mul_div_cancel_left₀ _ (show (b+1:ℝ) ≠ 0 by positivity),mul_comm] using h

/-- The vector-valued episodic estimator shares the same episode clock and
the same random active set in every coordinate. -/
theorem episodic_vector {μ : Measure Z} [IsProbabilityMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    {b H d : ℕ} (X : ℕ → Z → Fin (b+1) → Ω)
    (law : ∀ i, MeasurePreserving (X i) μ (Measure.pi (fun _ : Fin (b+1) => ν)))
    (ind : ∀ ⦃i j⦄, i ≠ j → IndepFun (X i) (X j) μ)
    (T : Ω → ℕ) (hT : Measurable T) (hn : ∀ w, 1 ≤ T w) (hH : ∀ w, T w ≤ H)
    (f : ℕ → Ω → Fin d → ℝ) (hm : ∀ t j, Measurable (fun w => f t w j))
    (hi : ∀ t < H, ∀ j, IntegrableOn (fun w => f t w j) (alive T t) ν) :
    ∀ᵐ z ∂μ, Tendsto (fun u : ℕ => fun k => Occupation.physicalSum
      (fun i => episodeLength T (X i z)) (fun i t => Episodic.rowAverage (alive T t) (fun w => f t w k) (X i z)) u / u)
      atTop (𝓝 (fun k => (∑ t ∈ range H, Occupation.activeProbability (b+1) (ν.real (alive T t)) *
        ((∫ w in alive T t, f t w k ∂ν) / ν.real (alive T t))) /
        ∑ t ∈ range H, Occupation.activeProbability (b+1) (ν.real (alive T t)))) := by
  have h k := episodic_renewal ν X law ind T hT hn hH (fun t w => f t w k) (fun t => hm t k) (fun t ht => hi t ht k)
  filter_upwards [ae_all_iff.mpr h] with z hz
  exact tendsto_pi_nhds.mpr fun k => (hz k).2


section Objective
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [Nonempty ι]
local instance : MeasurableSpace (E →L[ℝ] ℝ) := borel _
local instance : BorelSpace (E →L[ℝ] ℝ) := ⟨rfl⟩

/-- The sampled task loss is the winning branch. Each candidate has a
separate Q loss evaluated on the frozen history; all enter its mean. -/
def replayLoss (a q : ι → E → Ω → ℝ) (v : E) (w : Ω) :=
  WTA.best (fun i => a i v w) + (∑ i, q i v w)/(Fintype.card ι:ℝ)

def replayDerivative (D : Ω → E →L[ℝ] ℝ) (Q : ι → Ω → E →L[ℝ] ℝ) (w : Ω) : E →L[ℝ] ℝ :=
  D w + (Fintype.card ι:ℝ)⁻¹ • ∑ i, Q i w

theorem replay_derivative (a q : ι → E → Ω → ℝ) (θ : E) (w : Ω) (j : ι)
    (D : Ω → E →L[ℝ] ℝ) (Q : ι → Ω → E →L[ℝ] ℝ)
    (hc : ∀ i, ContinuousAt (fun v => a i v w) θ)
    (hj : ∀ i, i ≠ j → a j θ w < a i θ w)
    (ha : HasFDerivAt (fun v => a j v w) (D w) θ)
    (hq : ∀ i, HasFDerivAt (fun v => q i v w) (Q i w) θ) :
    HasFDerivAt (fun v => replayLoss a q v w) (replayDerivative D Q w) θ := by
  have qa := (HasFDerivAt.fun_sum (u := univ) (fun i _ => hq i)).const_smul (Fintype.card ι:ℝ)⁻¹
  have ta := WTA.exact_replay_derivative (fun i v => a i v w) θ j (D w) hc hj ha
  simpa [replayLoss,replayDerivative,Pi.add_def,Pi.smul_def,smul_eq_mul,div_eq_inv_mul] using ta.add qa

/-- Local hypotheses on the frozen sampled branches. The derivative of the
objective and physical-time gradient laws are conclusions. -/
structure FrozenBranches (μ : Measure Ω) (θ : E) (a q : ι → E → Ω → ℝ)
    (j : Ω → ι) (D : Ω → E →L[ℝ] ℝ) (Q : ι → Ω → E →L[ℝ] ℝ) : Prop where
  localDomination : ∃ s ∈ 𝓝 θ, ∃ envelope : Ω → ℝ,
    (∀ v ∈ s, AEStronglyMeasurable (replayLoss a q v) μ) ∧
    Integrable (replayLoss a q θ) μ ∧ Integrable envelope μ ∧
    (∀ᵐ w ∂μ, ∀ v ∈ s, ‖replayLoss a q v w - replayLoss a q θ w‖ ≤ envelope w * ‖v-θ‖)
  measurableDerivative : Measurable (replayDerivative D Q)
  regularBranches : ∀ᵐ w ∂μ, (∀ i, ContinuousAt (fun v => a i v w) θ) ∧
    (∀ i, i ≠ j w → a (j w) θ w < a i θ w) ∧
    HasFDerivAt (fun v => a (j w) v w) (D w) θ ∧
    ∀ i, HasFDerivAt (fun v => q i v w) (Q i w) θ

theorem frozen_on_stratum (μ : Measure Ω) (θ : E) (a q : ι → E → Ω → ℝ)
    (j : Ω → ι) (D : Ω → E →L[ℝ] ℝ) (Q : ι → Ω → E →L[ℝ] ℝ)
    [SecondCountableTopology (E →L[ℝ] ℝ)] (h : FrozenBranches μ θ a q j D Q) :
    Integrable (replayDerivative D Q) μ ∧
    HasFDerivAt (fun v => ∫ w, replayLoss a q v w ∂μ) (∫ w, replayDerivative D Q w ∂μ) θ := by
  obtain ⟨s,hs,B,hm,hi,hB,hl⟩ := h.localDomination
  apply hasFDerivAt_integral_of_dominated_loc_of_lip' hs hm hi h.measurableDerivative.aestronglyMeasurable hl hB
  filter_upwards [h.regularBranches] with w hw
  exact replay_derivative a q θ w (j w) D Q hw.1 hw.2.1 hw.2.2.1 hw.2.2.2

/-- Both policy objectives are finite sums of fixed-stratum integrals.
For refill b_t is 1/E[T]; for episodes it is c_B(S_t)/E[max T_i]. -/
def frozenObjective (μ : Measure Ω) (T : Ω → ℕ) (H : ℕ) (b : ℕ → ℝ)
    (a q : ℕ → ι → E → Ω → ℝ) (v : E) :=
  ∑ t ∈ range H, b t * ∫ w in alive T t, replayLoss (a t) (q t) v w ∂μ

def objectiveDerivative (μ : Measure Ω) (T : Ω → ℕ) (H : ℕ) (b : ℕ → ℝ)
    (D : ℕ → Ω → E →L[ℝ] ℝ) (Q : ℕ → ι → Ω → E →L[ℝ] ℝ) : E →L[ℝ] ℝ :=
  ∑ t ∈ range H, b t • ∫ w in alive T t, replayDerivative (D t) (Q t) w ∂μ

theorem frozen_objective_derivative (μ : Measure Ω) (θ : E) (T : Ω → ℕ) {H : ℕ}
    (b : ℕ → ℝ) (a q : ℕ → ι → E → Ω → ℝ)
    (j : ℕ → Ω → ι) (D : ℕ → Ω → E →L[ℝ] ℝ) (Q : ℕ → ι → Ω → E →L[ℝ] ℝ)
    [SecondCountableTopology (E →L[ℝ] ℝ)]
    (h : ∀ t < H, FrozenBranches (μ.restrict (alive T t)) θ (a t) (q t) (j t) (D t) (Q t)) :
    HasFDerivAt (frozenObjective μ T H b a q) (objectiveDerivative μ T H b D Q) θ := by
  apply HasFDerivAt.fun_sum
  intro t ht
  have der := (frozen_on_stratum _ θ (a t) (q t) (j t) (D t) (Q t) (h t (mem_range.mp ht))).2
  simpa [Pi.smul_def,smul_eq_mul] using der.const_smul (b t)

theorem objective_coordinate (μ : Measure Ω) (θ : E) (T : Ω → ℕ) {H : ℕ}
    (b : ℕ → ℝ) (a q : ℕ → ι → E → Ω → ℝ)
    (j : ℕ → Ω → ι) (D : ℕ → Ω → E →L[ℝ] ℝ) (Q : ℕ → ι → Ω → E →L[ℝ] ℝ)
    [SecondCountableTopology (E →L[ℝ] ℝ)]
    (h : ∀ t < H, FrozenBranches (μ.restrict (alive T t)) θ (a t) (q t) (j t) (D t) (Q t))
    (v : E) :
    objectiveDerivative μ T H b D Q v =
      ∑ t ∈ range H, b t * ∫ w in alive T t, replayDerivative (D t) (Q t) w v ∂μ := by
  simp only [objectiveDerivative,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  exact sum_congr rfl (fun t ht => congrArg (b t * ·)
    (ContinuousLinearMap.integral_apply (frozen_on_stratum _ θ _ _ _ _ _ (h t (mem_range.mp ht))).1 v))


/-- Coordinate observations are evaluations of the sampled Fréchet
derivative. Zero padding after the cap permits measurability assumptions
only at the finitely many scored ticks. -/
def gradientObservation {d : ℕ} (H : ℕ) (V : Fin d → E) (D : ℕ → Ω → E →L[ℝ] ℝ)
    (Q : ℕ → ι → Ω → E →L[ℝ] ℝ) (t : ℕ) (w : Ω) (k : Fin d) : ℝ :=
  if t < H then replayDerivative (D t) (Q t) w (V k) else 0

theorem gradient_regular (μ : Measure Ω) (θ : E) (T : Ω → ℕ) {H d : ℕ} (V : Fin d → E)
    (a q : ℕ → ι → E → Ω → ℝ) (j : ℕ → Ω → ι)
    (D : ℕ → Ω → E →L[ℝ] ℝ) (Q : ℕ → ι → Ω → E →L[ℝ] ℝ)
    [SecondCountableTopology (E →L[ℝ] ℝ)]
    (h : ∀ t < H, FrozenBranches (μ.restrict (alive T t)) θ (a t) (q t) (j t) (D t) (Q t)) :
    (∀ t k, Measurable (fun w => gradientObservation H V D Q t w k)) ∧
    (∀ t < H, ∀ k, IntegrableOn (fun w => gradientObservation H V D Q t w k) (alive T t) μ) := by
  constructor
  · intro t k
    by_cases ht : t < H
    · simp only [gradientObservation,if_pos ht]
      exact ((ContinuousLinearMap.apply ℝ ℝ (V k)).continuous.measurable).comp (h t ht).measurableDerivative
    · simp only [gradientObservation,if_neg ht]
      exact measurable_const
  · intro t ht k
    simp only [gradientObservation,if_pos ht]
    exact (ContinuousLinearMap.apply ℝ ℝ (V k)).integrable_comp
      (frozen_on_stratum _ θ _ _ _ _ _ (h t ht)).1

/-- With actual slot refill and independently renewed histories within each
slot, the observed raw gradients converge to the derivative of the frozen
objective, on all coordinates of any chosen finite basis simultaneously. -/
theorem refill_gradient {μ : Measure Z} [IsProbabilityMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (θ : E) {b H d : ℕ} (V : Fin d → E) (X : Fin (b+1) → ℕ → Z → Ω)
    (law : ∀ k i, MeasurePreserving (X k i) μ ν)
    (ind : ∀ k, ∀ ⦃i l⦄, i ≠ l → IndepFun (X k i) (X k l) μ)
    (T : Ω → ℕ) (hT : Measurable T) (hn : ∀ w, 1 ≤ T w) (hH : ∀ w, T w ≤ H)
    (a q : ℕ → ι → E → Ω → ℝ) (j : ℕ → Ω → ι)
    (D : ℕ → Ω → E →L[ℝ] ℝ) (Q : ℕ → ι → Ω → E →L[ℝ] ℝ)
    [SecondCountableTopology (E →L[ℝ] ℝ)]
    (h : ∀ t < H, FrozenBranches (ν.restrict (alive T t)) θ (a t) (q t) (j t) (D t) (Q t)) :
    let c := fun _ : ℕ => 1 / ∫ w, (T w:ℝ) ∂ν
    ∀ᵐ z ∂μ, Tendsto (fun u : ℕ => fun k => (∑ l, Occupation.physicalSum (fun i => T (X l i z))
      (fun i t => gradientObservation H V D Q t (X l i z) k) u / u) / (b+1:ℝ)) atTop
      (𝓝 (fun k => fderiv ℝ (frozenObjective ν T H c a q) θ (V k))) := by
  let c := fun _ : ℕ => 1 / ∫ w, (T w:ℝ) ∂ν
  have reg := gradient_regular ν θ T V a q j D Q h
  have lim := refill_batch ν X law ind T hT hn hH (gradientObservation H V D Q) reg.1 reg.2
  have deriv := (frozen_objective_derivative ν θ T c a q j D Q h).fderiv
  have coord (k : Fin d) : scheduleMean ν T (fun t w => gradientObservation H V D Q t w k) H =
      fderiv ℝ (frozenObjective ν T H c a q) θ (V k) := by
    rw [deriv,objective_coordinate ν θ T c a q j D Q h]
    unfold scheduleMean
    rw [sum_div]
    apply sum_congr rfl
    intro t ht
    simp [c,gradientObservation,mem_range.mp ht,div_eq_inv_mul]
  exact lim.mono (fun z hz => (funext coord) ▸ hz.2)

/-- The episodic theorem differentiates the same per-row task/Q expression,
with strata weighted by c_B(S_t)/E[max T_i] and random active-row means.
No derivative of the sample law enters. -/
theorem episodic_gradient {μ : Measure Z} [IsProbabilityMeasure μ] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (θ : E) {b H d : ℕ} (V : Fin d → E) (X : ℕ → Z → Fin (b+1) → Ω)
    (law : ∀ i, MeasurePreserving (X i) μ (Measure.pi (fun _ : Fin (b+1) => ν)))
    (ind : ∀ ⦃i l⦄, i ≠ l → IndepFun (X i) (X l) μ)
    (T : Ω → ℕ) (hT : Measurable T) (hn : ∀ w, 1 ≤ T w) (hH : ∀ w, T w ≤ H)
    (a q : ℕ → ι → E → Ω → ℝ) (j : ℕ → Ω → ι)
    (D : ℕ → Ω → E →L[ℝ] ℝ) (Q : ℕ → ι → Ω → E →L[ℝ] ℝ)
    [SecondCountableTopology (E →L[ℝ] ℝ)]
    (h : ∀ t < H, FrozenBranches (ν.restrict (alive T t)) θ (a t) (q t) (j t) (D t) (Q t)) :
    let c := fun t => Occupation.batchFactor (b+1) (ν.real (alive T t)) /
      (∫ v, (episodeLength T v:ℝ) ∂Measure.pi (fun _ : Fin (b+1) => ν))
    ∀ᵐ z ∂μ, Tendsto (fun u : ℕ => fun k => Occupation.physicalSum (fun i => episodeLength T (X i z))
      (fun i t => Episodic.rowAverage (alive T t) (fun w => gradientObservation H V D Q t w k) (X i z)) u / u)
      atTop (𝓝 (fun k => fderiv ℝ (frozenObjective ν T H c a q) θ (V k))) := by
  let m := ∑ t ∈ range H, Occupation.activeProbability (b+1) (ν.real (alive T t))
  let c := fun t => Occupation.batchFactor (b+1) (ν.real (alive T t)) /
    (∫ v, (episodeLength T v:ℝ) ∂Measure.pi (fun _ : Fin (b+1) => ν))
  have reg := gradient_regular ν θ T V a q j D Q h
  have lim := episodic_vector ν X law ind T hT hn hH (gradientObservation H V D Q) reg.1 reg.2
  have deriv := (frozen_objective_derivative ν θ T c a q j D Q h).fderiv
  have coord (k : Fin d) :
      (∑ t ∈ range H, Occupation.activeProbability (b+1) (ν.real (alive T t)) *
        ((∫ w in alive T t, gradientObservation H V D Q t w k ∂ν) / ν.real (alive T t))) / m =
      fderiv ℝ (frozenObjective ν T H c a q) θ (V k) := by
    rw [deriv,objective_coordinate ν θ T c a q j D Q h,sum_div]
    apply sum_congr rfl
    intro t ht
    dsimp only [c]
    rw [episode_mean_length ν T hT hH,Occupation.activeProbability_factor]
    simp only [gradientObservation,if_pos (mem_range.mp ht)]
    by_cases hz : ν.real (alive T t) = 0
    · have z := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz
      simp [hz,Measure.restrict_eq_zero.mpr z]
    · dsimp only [m]
      field_simp
  exact lim.mono (fun z hz => (funext coord) ▸ hz)

end Objective

end CoRe.Policy
