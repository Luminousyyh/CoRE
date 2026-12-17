import CoRe.Halting
import CoRe.Readout
import CoRe.Policy
import Mathlib.Probability.Distributions.Bernoulli

noncomputable section
namespace CoRe.Fresh
open MeasureTheory Set Finset ProbabilityTheory
open scoped Topology ENNReal

def threshold (H : ℕ) : Measure ℕ := uniformOn ((Finset.Icc 2 H : Finset ℕ) : Set ℕ)
def draw (H : ℕ) (ε : unitInterval) : Measure (Bool × ℕ) := (bernoulliMeasure true false ε).prod (threshold H)
def above (H t : ℕ) : Set (Bool × ℕ) := ({true}:Set Bool) ×ˢ (Finset.Icc (t+1) H : Finset ℕ)

theorem threshold_probability {H : ℕ} (hH : 2 ≤ H) : IsProbabilityMeasure (threshold H) := by
  apply isProbabilityMeasure_uniformOn (Finset.finite_toSet _)
  exact ⟨2,Finset.mem_Icc.mpr ⟨le_rfl,hH⟩⟩

theorem draw_probability {H : ℕ} (hH : 2 ≤ H) (ε : unitInterval) : IsProbabilityMeasure (draw H ε) := by
  have := threshold_probability hH
  unfold draw
  infer_instance

theorem above_measurable (H t : ℕ) : MeasurableSet (above H t) :=
  (measurableSet_singleton true).prod (Finset.measurableSet _)

theorem veto_mass {H t : ℕ} (ht : 1 ≤ t) (hH : t < H) (ε : unitInterval) :
    (draw H ε).real (above H t) = Halting.veto (ε:ℝ) H (t-1) := by
  have := threshold_probability (by omega : 2 ≤ H)
  rw [draw,above,measureReal_prod_prod,bernoulliMeasure_real_apply_of_mem_of_notMem ε
    (measurableSet_singleton _) (by decide) (by decide)]
  rw [threshold,Halting.minimum_above ht hH]
  unfold Halting.veto
  rw [show t-1+1=t by omega,mul_div_assoc]

/-- History includes the decision whether the head requested a halt; the
fresh independent draws occur after this information. -/
def continueEvent {Ω : Type*} (baseHalt : Set Ω) (H t : ℕ) : Set (Ω × (Bool × ℕ)) :=
  {z | z.1 ∉ baseHalt ∨ z.2 ∈ above H t}

theorem history_continuation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H t : ℕ} (ht : 1 ≤ t) (hH : t < H) (ε : unitInterval) (A S : Set Ω) (ma : MeasurableSet A) (hm : MeasurableSet S)
    (hA : 0 < μ.real A) :
    Readout.given (μ.prod (draw H ε)) (continueEvent S H t) (A ×ˢ (Set.univ : Set (Bool × ℕ))) =
      1 - (1-Halting.veto (ε:ℝ) H (t-1)) * (μ.real (A ∩ S) / μ.real A) ∧
    Halting.veto (ε:ℝ) H (t-1) ≤ Readout.given (μ.prod (draw H ε)) (continueEvent S H t)
      (A ×ˢ (Set.univ : Set (Bool × ℕ))) := by
  have := draw_probability (by omega : 2 ≤ H) ε
  let ν := draw H ε
  let V := above H t
  have dec : (A ×ˢ (Set.univ : Set (Bool × ℕ))) ∩ continueEvent S H t =
      ((A \ S) ×ˢ (Set.univ : Set (Bool × ℕ))) ∪ (A ×ˢ V ∩ S ×ˢ V) := by
    ext x; simp [continueEvent,V,Set.mem_prod]; tauto
  have both : (A ×ˢ V ∩ S ×ˢ V) = (A ∩ S) ×ˢ V := by ext x; simp [Set.mem_prod]; tauto
  have dis : Disjoint ((A \ S) ×ˢ (Set.univ : Set (Bool × ℕ))) ((A ∩ S) ×ˢ V) :=
    Set.disjoint_left.mpr (fun x hx hy => hx.1.2 hy.1.2)
  have hs : μ.real (A \ S) + μ.real (A ∩ S) = μ.real A := measureReal_sdiff_add_inter hm
  have val := veto_mass ht hH ε
  have eq : Readout.given (μ.prod ν) (continueEvent S H t) (A ×ˢ (Set.univ : Set (Bool × ℕ))) =
      1 - (1-Halting.veto (ε:ℝ) H (t-1)) * (μ.real (A ∩ S) / μ.real A) := by
    rw [Readout.given,dec,both,measureReal_union dis ((ma.inter hm).prod (above_measurable H t)),
        measureReal_prod_prod,measureReal_prod_prod,measureReal_prod_prod,probReal_univ,mul_one,mul_one]
    change (_ + _*(draw H ε).real (above H t)) / _ = _
    rw [val]
    field_simp
    nlinarith
  refine ⟨eq,?_⟩
  rw [eq]
  have bound : μ.real (A ∩ S) / μ.real A ≤ 1 := (div_le_one hA).mpr (measureReal_mono inter_subset_left)
  have hv : Halting.veto (ε:ℝ) H (t-1) ≤ 1 := val ▸ measureReal_le_one
  nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr bound)]


/-- The finite path clock only uses nonterminal physical tick indices.
Events after the clock are deterministic empty, leaving independence intact. -/
def stream (H : ℕ) (ε : unitInterval) := Measure.pi (fun _ : Fin H => draw H ε)
def tick (H t : ℕ) : Set (Fin H → Bool × ℕ) :=
  if h : t < H then (fun x => x ⟨t,h⟩) ⁻¹' above H t else ∅

theorem measurable_tick (H t : ℕ) : MeasurableSet (tick H t) := by
  unfold tick
  split_ifs with h
  · exact (measurable_pi_apply _) (above_measurable H t)
  · exact MeasurableSet.empty

theorem tick_mass {H t : ℕ} (ht : 1 ≤ t) (hH : t < H) (ε : unitInterval) :
    (stream H ε).real (tick H t) = Halting.veto (ε:ℝ) H (t-1) := by
  have := draw_probability (by omega : 2 ≤ H) ε
  simpa [tick,dif_pos hH,stream,Measure.real,measurePreserving_eval (fun _ : Fin H => draw H ε) ⟨t,hH⟩ |>.measure_preimage (above_measurable H t).nullMeasurableSet]
    using veto_mass ht hH ε

theorem independent_ticks {H : ℕ} (hH : 2 ≤ H) (ε : unitInterval) : iIndepSet (tick H) (stream H ε) := by
  classical
  have := draw_probability hH ε
  rw [iIndepSet_iff_meas_biInter (measurable_tick H)]
  intro s
  by_cases all : ∀ t ∈ s, t < H
  · let J := fun i : Fin H => if i.val ∈ s then above H i.val else Set.univ
    have eq : (⋂ t ∈ s, tick H t) = Set.univ.pi J := by
      ext v
      change (v ∈ ⋂ t ∈ s, tick H t) ↔ _
      simp only [Set.mem_iInter,Set.mem_univ_pi]
      constructor
      · intro hv i
        by_cases h : i.val ∈ s
        · simpa [J,h,tick,i.isLt] using hv i.val h
        · simp [J,h]
      · intro hv t ht
        have ih := hv ⟨t,all t ht⟩
        simpa [tick,all t ht,J,ht] using ih
    rw [eq,stream,Measure.pi_pi]
    have mass (i : Fin H) : (draw H ε) (J i) =
        (if i.val ∈ s then (stream H ε) (tick H i.val) else 1) := by
      by_cases h : i.val ∈ s
      · simp only [J,if_pos h,tick,dif_pos i.isLt,stream]
        exact ((measurePreserving_eval (fun _ : Fin H => draw H ε) i).measure_preimage (above_measurable H i.val).nullMeasurableSet).symm
      · simp [J,h]
    simp_rw [mass]
    rw [←Finset.prod_filter]
    apply Finset.prod_bij' (fun i _ => i.val) (fun t ht => ⟨t,all t ht⟩)
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · exact fun _ _ => rfl
    · exact fun i hi => (mem_filter.mp hi).2
    · exact fun t ht => mem_filter.mpr ⟨mem_univ _, ht⟩
  · push_neg at all
    obtain ⟨t,ht,hout⟩ := all
    have e : tick H t = ∅ := by simp [tick,not_lt.mpr hout]
    have z : (⋂ t ∈ s, tick H t) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
      by have h := Set.mem_iInter₂.mp hx t ht; rw [e] at h; exact h
    rw [z,measure_empty,Finset.prod_eq_zero ht (by rw [e,measure_empty])]

theorem dwell_with_fresh_veto {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H t n : ℕ} (hH : 2 ≤ H) (ht : 1 ≤ t) (hcap : t+n ≤ H) (ε : unitInterval)
    (C : Ω → ℕ → Bool) (hit : 0 < μ.real (Readout.firstHitEvent C t)) :
    Readout.given (μ.prod (stream H ε)) (Readout.dwellTail C (tick H) H t n)
      ((Readout.firstHitEvent C t) ×ˢ (Set.univ : Set (Fin H → Bool × ℕ))) =
      (∏ s ∈ Finset.Ico t (t+n), Halting.veto (ε:ℝ) H (s-1)) *
        Readout.given μ (Readout.stayEvent C t n) (Readout.firstHitEvent C t) := by
  have := draw_probability hH ε
  have : IsProbabilityMeasure (stream H ε) := by unfold stream; infer_instance
  rw [Readout.dwell_product μ (stream H ε) C (tick H) (measurable_tick H) (independent_ticks hH ε) H t n hcap hit]
  congr 1
  exact prod_congr rfl (fun s hs => tick_mass (ht.trans (mem_Ico.mp hs).1) ((mem_Ico.mp hs).2.trans_le hcap) ε)

/-- When the coin and threshold are drawn once per residency, every
admissible actual stopping time dominates the always-request stopping time.
At H=16 and ε=1/10 the tail sum for the latter equals 9/5. -/
theorem sticky16 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Bool × ℕ → ℕ) (hm : Measurable (Function.uncurry T))
    (hp : ∀ w z, 1 ≤ T w z) (hcap : ∀ w z, T w z ≤ 16)
    (respect : ∀ w z t, 1 ≤ t → t < 16 → z ∈ above 16 t → t < T w z) :
    let ε : unitInterval := ⟨1/10,by constructor <;> norm_num⟩
    (9/5:ℝ) ≤ ∫ x, (T x.1 x.2:ℝ) ∂μ.prod (draw 16 ε) := by
  let ε : unitInterval := ⟨1/10,by constructor <;> norm_num⟩
  let P := μ.prod (draw 16 ε)
  have := draw_probability (by norm_num : 2 ≤ 16) ε
  have h := Policy.mean_length P (Function.uncurry T) hm (fun x => hcap x.1 x.2)
  change (9/5:ℝ) ≤ ∫ x, ((Function.uncurry T x : ℕ):ℝ) ∂P
  rw [h]
  let f (t : ℕ) := if t = 0 then (1:ℝ) else Halting.veto (1/10:ℝ) 16 (t-1)
  have val : (∑ t ∈ range 16, f t) = 9/5 := by
    norm_num [f,Halting.veto,Finset.sum_range_succ]
  rw [←val]
  apply sum_le_sum
  intro t ht
  by_cases hz : t = 0
  · subst t
    have full : Policy.alive (Function.uncurry T) 0 = Set.univ :=
      Set.eq_univ_of_forall fun x => hp x.1 x.2
    simp [f,full,P]
  · have t0 : 1 ≤ t := by omega
    have ub := mem_range.mp ht
    have sub : (Set.univ : Set Ω) ×ˢ above 16 t ⊆ Policy.alive (Function.uncurry T) t :=
      fun x hx => respect _ _ t t0 ub hx.2
    have lower := measureReal_mono (μ := P) sub
    rw [show P.real ((Set.univ : Set Ω) ×ˢ above 16 t) = _ from measureReal_prod_prod _ _,
      probReal_univ,one_mul,veto_mass t0 ub ε] at lower
    simpa [f,hz,ε] using lower


/-- A stopped residence is disintegrated at every reached history before
the fresh veto. Only the physical update identity on that history is assumed.
This derives survival inequalities on the original law, even after
conditioning it on a puzzle. -/
theorem stopping_floor {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H : ℕ} (hH : 2 ≤ H) (ε : unitInterval) (T : Ω → ℕ) (hT : Measurable T)
    (hstart : ∀ w, 1 ≤ T w) (hcap : ∀ w, T w ≤ H)
    (S : ℕ → Set Ω) (hS : ∀ i, MeasurableSet (S i))
    (step : ∀ i, i+1 < H → μ.real (Policy.alive T (i+1)) =
      (μ.prod (draw H ε)).real (((Policy.alive T i) ×ˢ (Set.univ : Set (Bool × ℕ))) ∩ continueEvent (S i) H (i+1))) :
    (∀ i < H, Halting.survival (Halting.veto (ε:ℝ) H) i ≤ μ.real (Policy.alive T i)) ∧
    (∑ i ∈ range H, Halting.survival (Halting.veto (ε:ℝ) H) i) ≤ ∫ w, (T w:ℝ) ∂μ := by
  have := draw_probability hH ε
  have pos (i : ℕ) : 0 ≤ Halting.veto (ε:ℝ) H i := by
    unfold Halting.veto
    exact div_nonneg (mul_nonneg ε.2.1 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have surv (i : ℕ) (hi : i < H) : Halting.survival (Halting.veto (ε:ℝ) H) i ≤ μ.real (Policy.alive T i) := by
    induction i with
    | zero =>
      have full : Policy.alive T 0 = Set.univ := Set.eq_univ_of_forall hstart
      simp [full,Halting.survival_zero]
    | succ i ih =>
      have prev := ih (by omega)
      rw [Halting.survival_succ]
      apply (mul_le_mul_of_nonneg_right prev (pos i)).trans
      by_cases hs : 0 < μ.real (Policy.alive T i)
      · have h := (history_continuation μ (by omega : 1 ≤ i+1) hi ε _ _ (Policy.alive_measurable T hT i) (hS i) hs).2
        rw [Readout.given,measureReal_prod_prod,probReal_univ,mul_one,←step i hi] at h
        simpa [mul_comm] using (le_div_iff₀ hs).mp h
      · have hz := le_antisymm (le_of_not_gt hs) (measureReal_nonneg (μ := μ) (s := Policy.alive T i))
        simp [hz]
  refine ⟨surv,?_⟩
  rw [Policy.mean_length μ T hT hcap]
  exact sum_le_sum fun i hi => surv i (mem_range.mp hi)

/-- At a finite cap, the always-request survival product has strictly
positive depth-two occupation whenever ε>0, whereas immediate episodic
halting has zero mass there. -/
theorem reversal {H : ℕ} (hH : 2 ≤ H) (ε : unitInterval) (hε : 0 < (ε:ℝ)) :
    Occupation.tailWeight (range H) (fun i => if i = 0 then 1 else 0) 1 = 0 ∧
    0 < Occupation.tailWeight (range H) (Halting.survival (Halting.veto (ε:ℝ) H)) 1 ∧
    Occupation.tailWeight (range H) (Halting.survival (Halting.veto (ε:ℝ) H)) 1 =
      1 - 1 / ∑ i ∈ range H, Halting.survival (Halting.veto (ε:ℝ) H) i := by
  let v := Halting.veto (ε:ℝ) H
  have non (i : ℕ) : 0 ≤ Halting.survival v i := by
    apply prod_nonneg; intro j _
    exact div_nonneg (mul_nonneg ε.2.1 (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have h1 : 0 < Halting.survival v 1 := by
    simp only [Halting.survival,prod_range_one,v,Halting.veto,zero_add]
    have h : (0:ℝ) < (H-1:ℕ) := Nat.cast_pos.mpr (by omega)
    positivity
  let A := (range H).filter (1 ≤ ·)
  have num : 0 < ∑ i ∈ A, Halting.survival v i :=
    h1.trans_le (single_le_sum (fun i _ => non i) (mem_filter.mpr ⟨mem_range.mpr (by omega), le_rfl⟩))
  have split : (∑ i ∈ A, Halting.survival v i) + 1 = ∑ i ∈ range H, Halting.survival v i := by
    have h := sum_filter_add_sum_filter_not (range H) (1 ≤ ·) (Halting.survival v)
    have eq : (range H).filter (fun i => ¬1 ≤ i) = {0} := by
      ext i; simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]; omega
    rw [eq] at h
    simpa [A,Halting.survival_zero] using h
  have den : 0 < ∑ i ∈ range H, Halting.survival v i := by linarith
  refine ⟨?_, div_pos num den,?_⟩
  · unfold Occupation.tailWeight
    have e : ∀ i ∈ (range H).filter (1 ≤ ·), (if i = 0 then (1:ℝ) else 0) = 0 :=
      fun i hi => if_neg (by have := (mem_filter.mp hi).2; omega)
    rw [sum_eq_zero e,zero_div]
  · unfold Occupation.tailWeight
    apply (div_eq_iff den.ne').mpr
    rw [sub_mul,one_mul,div_mul_cancel₀ _ den.ne']
    linarith


/-- Synchronized constant-length slots have the same completed-cycle
counter, partial-cycle depth and row average as the episode clock at every
physical update, for arbitrary histories of the common sampled rows. -/
theorem synchronized {Ω : Type*} [MeasurableSpace Ω] (b H : ℕ) (X : ℕ → Fin (b+1) → Ω) (f : ℕ → Ω → ℝ) (u : ℕ) :
    let c := Occupation.completed (fun _ => H) u
    let t := u - Occupation.clock (fun _ => H) c
    t < H →
    Episodic.rowAverage (Policy.alive (fun _ : Ω => H) t) (f t) (X c) =
      (∑ i, f t (X c i)) / (b+1:ℝ) ∧
    Policy.episodeLength (fun _ : Ω => H) (X c) = H := by
  dsimp only
  intro ht
  have eq : Policy.alive (fun _ : Ω => H) (u - Occupation.clock (fun _ => H) (Occupation.completed (fun _ => H) u)) = Set.univ :=
    Set.eq_univ_of_forall fun _ => ht
  rw [eq,Policy.row_average_formula]
  constructor
  · simp
  · apply le_antisymm (Finset.sup_le fun _ _ => le_rfl)
    exact Finset.le_sup (f := fun _ : Fin (b+1) => H) (Finset.mem_univ 0)

end CoRe.Fresh
