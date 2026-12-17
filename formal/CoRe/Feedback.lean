import CoRe.Fresh
import Mathlib.Probability.ConditionalProbability

noncomputable section
namespace CoRe.Feedback
open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]

def meanLoss (q : ι → Ω → ℝ) (C : ι → Ω → Bool) (w : Ω) : ℝ :=
  (∑ k, Halting.logitLoss (q k w) (C k w)) / Fintype.card ι

def reached (μ : Measure Ω) (T : Ω → ℕ) (i : ℕ) := cond μ (Policy.alive T i)
def requests (q : ι → Ω → ℝ) (J : Ω → ι) := {w | 0 < q (J w) w}
def right (C : ι → Ω → Bool) (J : Ω → ι) := {w | C (J w) w = true}

theorem reached_real (μ : Measure Ω) (T : Ω → ℕ) (hT : Measurable T) (i : ℕ) (S : Set Ω) :
    (reached μ T i).real S = μ.real (Policy.alive T i ∩ S) / μ.real (Policy.alive T i) := by
  simp [reached,Measure.real,cond_apply (Policy.alive_measurable T hT i),ENNReal.toReal_mul,
    ENNReal.toReal_inv,div_eq_inv_mul]

def signal (P : Measure Ω) (q : ι → Ω → ℝ) (C : ι → Ω → Bool) (J : Ω → ι) :=
  max (P.real (right C J) - Fintype.card ι * (∫ w, meanLoss q C w ∂P) / Real.log 2) 0

theorem signal_bounds (μ : Measure Ω) [IsProbabilityMeasure μ] (T : Ω → ℕ) (i : ℕ)
    (q : ι → Ω → ℝ) (C : ι → Ω → Bool) (J : Ω → ι) :
    signal (reached μ T i) q C J ∈ Set.Icc 0 1 := by
  by_cases ha : μ (Policy.alive T i) = 0
  · have h : reached μ T i = 0 := cond_eq_zero_of_meas_eq_zero ha
    simp [h,signal,Measure.real]
  · have : IsProbabilityMeasure (reached μ T i) := cond_isProbabilityMeasure ha
    have nn (w : Ω) : 0 ≤ meanLoss q C w :=
      div_nonneg (sum_nonneg (fun k _ => Halting.logitLoss_nonneg _ _)) (Nat.cast_nonneg _)
    have pen := div_nonneg (mul_nonneg (Nat.cast_nonneg (Fintype.card ι))
      (integral_nonneg (μ := reached μ T i) nn)) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    exact ⟨le_max_right _ _, max_le ((sub_le_self _ pen).trans measureReal_le_one) zero_le_one⟩

theorem signal_le_requests (P : Measure Ω) [IsProbabilityMeasure P]
    (q : ι → Ω → ℝ) (C : ι → Ω → Bool) (J : Ω → ι)
    (reg : ∀ k, Integrable (fun w => Halting.logitLoss (q k w) (C k w)) P)
    (hm : MeasurableSet {w | C (J w) w = true ∧ q (J w) w ≤ 0}) :
    signal P q C J ≤ P.real (requests q J) := by
  have miss := Halting.winner_miss_bound P q C J reg hm
  have inc : right C J ⊆ requests q J ∪ {w | C (J w) w = true ∧ q (J w) w ≤ 0} := by
    intro w hw
    by_cases h : 0 < q (J w) w
    · exact Or.inl h
    · exact Or.inr ⟨hw,le_of_not_gt h⟩
  have bd := (measureReal_mono (μ := P) inc).trans (measureReal_union_le _ _)
  unfold signal meanLoss
  rw [Halting.integral_mean_logits P]
  exact max_le (by linarith) measureReal_nonneg

theorem stopped_residency (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H : ℕ} (hH : 2 ≤ H) (ε : unitInterval) (T : Ω → ℕ) (hT : Measurable T)
    (hstart : ∀ w, 1 ≤ T w) (hcap : ∀ w, T w ≤ H)
    (q : ℕ → ι → Ω → ℝ) (C : ℕ → ι → Ω → Bool) (J : ℕ → Ω → ι)
    (mr : ∀ i, MeasurableSet (requests (q i) (J i)))
    (mm : ∀ i, MeasurableSet {w | C i (J i w) w = true ∧ q i (J i w) w ≤ 0})
    (reg : ∀ i, 0 < μ.real (Policy.alive T i) → ∀ k,
      Integrable (fun w => Halting.logitLoss (q i k w) (C i k w)) (reached μ T i))
    (step : ∀ i, i+1 < H → μ.real (Policy.alive T (i+1)) =
      (μ.prod (Fresh.draw H ε)).real (((Policy.alive T i) ×ˢ (Set.univ : Set (Bool × ℕ))) ∩
        Fresh.continueEvent (requests (q i) (J i)) H (i+1))) :
    let c := fun i => 1 - (1-Halting.veto (ε:ℝ) H i) * signal (reached μ T i) (q i) (C i) (J i)
    (∀ i, i+1 < H → 0 < μ.real (Policy.alive T i) →
      μ.real (Policy.alive T (i+1)) / μ.real (Policy.alive T i) ≤ c i) ∧
    (∀ i < H, μ.real (Policy.alive T i) ≤ Halting.survival c i) ∧
    (∫ w, (T w:ℝ) ∂μ) ≤ ∑ i ∈ range H, Halting.survival c i := by
  classical
  dsimp only
  let A := Policy.alive T
  let s i := signal (reached μ T i) (q i) (C i) (J i)
  let v := Halting.veto (ε:ℝ) H
  let c i := 1-(1-v i)*s i
  have := Fresh.draw_probability hH ε
  have vm (i : ℕ) (hi : i+1 < H) : (Fresh.draw H ε).real (Fresh.above H (i+1)) = v i := by
    simpa [v] using Fresh.veto_mass (by omega : 1 ≤ i+1) hi ε
  have stepBound (i : ℕ) (hi : i+1 < H) (ha : 0 < μ.real (A i)) :
      μ.real (A (i+1)) / μ.real (A i) ≤ c i := by
    have hp : μ (A i) ≠ 0 := fun h => by simp [Measure.real,h] at ha
    have : IsProbabilityMeasure (reached μ T i) := cond_isProbabilityMeasure hp
    have hb := signal_le_requests (reached μ T i) (q i) (C i) (J i) (reg i ha) (mm i)
    rw [reached_real μ T hT] at hb
    have hh := (Fresh.history_continuation μ (by omega : 1 ≤ i+1) hi ε (A i) _ (Policy.alive_measurable T hT i) (mr i) ha).1
    rw [Readout.given,measureReal_prod_prod,probReal_univ,mul_one,←step i hi] at hh
    have upper : v i ≤ 1 := vm i hi ▸ measureReal_le_one
    change _ ≤ 1-(1-v i)*s i
    rw [hh]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr upper)) _
  have surv (i : ℕ) (hi : i < H) : μ.real (A i) ≤ Halting.survival c i := by
    induction i with
    | zero =>
      have full : A 0 = Set.univ := Set.eq_univ_of_forall hstart
      simp [full,Halting.survival_zero]
    | succ i ih =>
      have prev := ih (by omega)
      rw [Halting.survival_succ]
      by_cases ha : 0 < μ.real (A i)
      · have b := stepBound i hi ha
        have cp : 0 ≤ c i := (div_nonneg measureReal_nonneg ha.le).trans b
        exact ((div_le_iff₀ ha).mp b).trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right prev cp)
      · have az := le_antisymm (le_of_not_gt ha) (measureReal_nonneg (μ := μ) (s := A i))
        have mz : μ (A i) = 0 := (measureReal_eq_zero_iff).mp az
        have pz : reached μ T i = 0 := cond_eq_zero_of_meas_eq_zero mz
        have cz : c i = 1 := by simp [c,s,signal,pz,Measure.real]
        have sub : A (i+1) ⊆ A i := fun w hw => Nat.lt_trans (Nat.lt_succ_self i) hw
        rw [cz,mul_one]
        exact (measureReal_mono sub).trans prev
  refine ⟨stepBound,surv,?_⟩
  rw [Policy.mean_length μ T hT hcap]
  exact sum_le_sum fun i hi => surv i (mem_range.mp hi)

theorem first_loss_schedule (μ : Measure Ω) [IsProbabilityMeasure μ] {H : ℕ} (hH : 0 < H)
    (T : Ω → ℕ) (hT : Measurable T) (hstart : ∀ w, 1 ≤ T w) (hcap : ∀ w, T w ≤ H)
    (q : ℕ → ι → Ω → ℝ) (C : ℕ → ι → Ω → Bool) :
    (∫ w, meanLoss (q 0) (C 0) w ∂reached μ T 0) ≤
      (∫ w, (T w:ℝ) ∂μ) * Policy.scheduleMean μ T (fun i => meanLoss (q i) (C i)) H := by
  have full : Policy.alive T 0 = Set.univ := Set.eq_univ_of_forall hstart
  have nn (i : ℕ) (w : Ω) : 0 ≤ meanLoss (q i) (C i) w :=
    div_nonneg (sum_nonneg fun k _ => Halting.logitLoss_nonneg _ _) (Nat.cast_nonneg _)
  have len : 0 < ∫ w, (T w:ℝ) ∂μ := by
    rw [Policy.mean_length μ T hT hcap]
    have b := single_le_sum (f := fun i => μ.real (Policy.alive T i))
      (fun i _ => measureReal_nonneg) (mem_range.mpr hH)
    rw [full,probReal_univ] at b
    linarith
  have first := single_le_sum (f := fun i => ∫ w in Policy.alive T i, meanLoss (q i) (C i) w ∂μ)
    (fun i _ => integral_nonneg (nn i)) (mem_range.mpr hH)
  rw [full,setIntegral_univ] at first
  unfold Policy.scheduleMean
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ len.ne']
  simpa [reached,full] using first

/-- At a finite positive-cap schedule, if the reached-row signal approaches one
at each nonterminal depth then the explicit residency upper bound approaches
the always-request floor. The terminal depth contributes no continuation factor. -/
theorem upper_tends_floor (H : ℕ) (v : ℕ → ℝ) (s : ℕ → ℕ → ℝ)
    (hs : ∀ j, j+1 < H → Filter.Tendsto (fun k => s k j) Filter.atTop (𝓝 1)) :
    Filter.Tendsto (fun k => ∑ i ∈ range H,
      Halting.survival (fun j => 1 - (1-v j)*s k j) i) Filter.atTop
      (𝓝 (∑ i ∈ range H, Halting.survival v i)) := by
  apply tendsto_finsetSum
  intro i hi
  apply tendsto_finsetProd
  intro j hj
  have lim := Filter.Tendsto.const_sub (1:ℝ) ((hs j (by
    have := mem_range.mp hi
    have := mem_range.mp hj
    omega)).const_mul (1-v j))
  simpa only [mul_one,sub_sub_cancel] using lim

/-- With no veto, only the first signal is needed for convergence to the floor.
Later signals may vary arbitrarily across reached or unreachable strata. -/
theorem zero_veto_upper_tends_one {H : ℕ} (hH : 0 < H) (s : ℕ → ℕ → ℝ)
    (box : ∀ k j, s k j ∈ Set.Icc 0 1)
    (hs : Filter.Tendsto (fun k => s k 0) Filter.atTop (𝓝 1)) :
    Filter.Tendsto (fun k => ∑ i ∈ range H,
      Halting.survival (fun j => 1-s k j) i) Filter.atTop (𝓝 1) := by
  let target (i : ℕ) : ℝ := if i=0 then 1 else 0
  have total : ∑ i ∈ range H, target i = 1 := by simp [target,hH]
  rw [show 𝓝 (1:ℝ) = 𝓝 (∑ i ∈ range H, target i) from congrArg 𝓝 total.symm]
  apply tendsto_finsetSum
  intro i hi
  cases i with
  | zero => simpa [target,Halting.survival_zero] using
      (tendsto_const_nhds (f := Filter.atTop (α := ℕ)) (x := (1:ℝ)))
  | succ i =>
    change Filter.Tendsto _ _ (𝓝 0)
    apply squeeze_zero _ _ (by simpa using hs.const_sub 1)
    · intro k
      exact prod_nonneg (fun j _ => sub_nonneg.mpr (box k j).2)
    · intro k
      have h := prod_le_prod_of_subset_of_le_one (f := fun j => 1-s k j)
        (s := ({0}:Finset ℕ)) (t := range (i+1)) (by simp)
        (fun j _ => sub_nonneg.mpr (box k j).2) (fun j _ _ => by linarith [(box k j).1])
      simpa [Halting.survival] using h

end CoRe.Feedback
