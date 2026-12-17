import CoRe.Feedback
import CoRe.Sampled

noncomputable section
open Set MeasureTheory ProbabilityTheory Finset
namespace CoRe.Stopping

/-- First requested non-vetoed halt, with a forced cap. Indices are zero based. -/
def stopAt {Ω : Type*} (H : ℕ) (request veto : ℕ → Ω → Bool) (w : Ω) (i : ℕ) : Prop :=
  H ≤ i+1 ∨ (request i w = true ∧ veto i w = false)

def length {Ω : Type*} (H : ℕ) (request veto : ℕ → Ω → Bool) (w : Ω) : ℕ := by
  classical
  exact Nat.find (show ∃ i, stopAt H request veto w i from ⟨H,Or.inl (by omega)⟩) + 1

theorem length_pos {Ω : Type*} (H : ℕ) (request veto : ℕ → Ω → Bool) (w : Ω) :
    1 ≤ length H request veto w := by unfold length; omega

theorem length_cap {Ω : Type*} {H : ℕ} (hH : 0 < H)
    (request veto : ℕ → Ω → Bool) (w : Ω) : length H request veto w ≤ H := by
  classical
  unfold length
  have h := Nat.find_min' (show ∃ i, stopAt H request veto w i from ⟨H,Or.inl (by omega)⟩)
    (show stopAt H request veto w (H-1) from Or.inl (by omega))
  omega

theorem alive_iff {Ω : Type*} (H : ℕ) (request veto : ℕ → Ω → Bool) (w : Ω) (i : ℕ) :
    i < length H request veto w ↔ ∀ j < i, ¬ stopAt H request veto w j := by
  classical
  unfold length
  rw [Nat.lt_succ_iff,Nat.le_find_iff]

theorem alive_succ {Ω : Type*} {H i : ℕ} (hi : i+1 < H)
    (request veto : ℕ → Ω → Bool) (w : Ω) :
    i+1 < length H request veto w ↔
      i < length H request veto w ∧ (request i w = false ∨ veto i w = true) := by
  rw [alive_iff,alive_iff]
  have h : (∀ j < i+1, ¬ stopAt H request veto w j) ↔
      (∀ j < i, ¬ stopAt H request veto w j) ∧ ¬ stopAt H request veto w i := by
    constructor
    · intro h; exact ⟨fun j hj => h j (by omega),h i (by omega)⟩
    · rintro ⟨h,h'⟩ j hj
      by_cases e : j = i
      · simpa [e] using h'
      · exact h j (by omega)
  rw [h]
  simp only [stopAt,show ¬ H ≤ i+1 by omega,false_or,not_and]
  cases request i w <;> cases veto i w <;> simp

theorem measurable_length {Ω : Type*} [MeasurableSpace Ω] (H : ℕ)
    (request veto : ℕ → Ω → Bool) (hr : ∀ i, Measurable (request i))
    (hv : ∀ i, Measurable (veto i)) : Measurable (length H request veto) := by
  classical
  apply Measurable.add_const
  apply measurable_find
  intro i
  exact (MeasurableSet.const _).union
    (((hr i) (measurableSet_singleton true)).inter ((hv i) (measurableSet_singleton false)))

/-- Pre-sampled complete network randomness is held in coordinate zero.
All later coordinates supply independent veto draws; their first components are unused. -/
abbrev Space (Ω : Type*) (H : ℕ) := Fin (H+1) → Ω × (Bool × ℕ)

variable {Ω : Type*} [MeasurableSpace Ω]

def law (μ : Measure Ω) (H : ℕ) (ε : unitInterval) : Measure (Space Ω H) :=
  Measure.pi (fun _ : Fin (H+1) => μ.prod (Fresh.draw H ε))

def request (H : ℕ) (R : ℕ → Ω → Bool) (i : ℕ) (w : Space Ω H) : Bool :=
  R i (w 0).1

def draw (H i : ℕ) (w : Space Ω H) : Bool × ℕ :=
  if h : i+1 < H+1 then (w ⟨i+1,h⟩).2 else (false,0)

def veto (H i : ℕ) (w : Space Ω H) : Bool := by
  classical
  exact decide (draw H i w ∈ Fresh.above H (i+1))

theorem measurable_request (H : ℕ) (R : ℕ → Ω → Bool) (hR : ∀ i, Measurable (R i)) (i : ℕ) :
    Measurable (request H R i) := (hR i).comp ((measurable_pi_apply 0).fst)

theorem measurable_draw (H i : ℕ) : Measurable (draw (Ω := Ω) H i) := by
  unfold draw
  split_ifs
  · exact (measurable_pi_apply _).snd
  · exact measurable_const

theorem measurable_veto (H i : ℕ) : Measurable (veto (Ω := Ω) H i) := by
  classical
  apply measurable_to_bool
  convert measurable_draw (Ω := Ω) H i (Fresh.above_measurable H (i+1)) using 1
  ext w
  simp [veto]


def past (H i : ℕ) : Finset (Fin (H+1)) := univ.filter (fun j => j.val ≤ i)

def fill (H i : ℕ) (p : ↥(past H i) → Ω × (Bool × ℕ)) : Space Ω H :=
  fun j => if h : j.val ≤ i then p ⟨j,by simp [past,h]⟩ else p ⟨0,by simp [past]⟩

theorem fill_measurable (H i : ℕ) : Measurable (fill (Ω := Ω) H i) := by
  apply measurable_pi_lambda
  intro j
  unfold fill
  split_ifs
  · exact measurable_pi_apply _
  · exact measurable_pi_apply _

@[simp] theorem fill_at (H i : ℕ) (w : Space Ω H) (j : Fin (H+1)) (hj : j.val ≤ i) :
    fill H i (fun k : past H i => w k) j = w j := by simp [fill,hj]

/-- Nonanticipation of the base decision. Coordinate zero contains the sampled
network path; coordinates 1 through i contain the preceding veto draws. -/
def Adapted (H : ℕ) (R : ℕ → Space Ω H → Bool) : Prop :=
  ∀ i u w, (∀ k : Fin (H+1), k.val ≤ i → u k = w k) → R i u = R i w

theorem network_request_adapted (H : ℕ) (R : ℕ → Ω → Bool) : Adapted H (request H R) := by
  intro i u w h
  simp only [request,h 0 (by simp)]

theorem alive_fill (H i : ℕ) (R : ℕ → Space Ω H → Bool) (ha : Adapted H R) (w : Space Ω H) :
    i < length H R (veto H)
      (fill H i (fun k : past H i => w k)) ↔ i < length H R (veto H) w := by
  rw [alive_iff,alive_iff]
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro hj
  have hr : R j (fill H i (fun k : past H i => w k)) = R j w :=
    ha j _ w (fun k hk => fill_at H i w k (by omega))
  have hd : draw H j (fill H i (fun k : past H i => w k)) = draw H j w := by
    unfold draw
    split_ifs with h
    · rw [fill_at H i w _ (by change j+1 ≤ i; omega)]
    · rfl
  have hv : veto H j (fill H i (fun k : past H i => w k)) = veto H j w := by
    unfold veto
    rw [hd]
  rw [stopAt,stopAt,hr,hv]

def feature (H i : ℕ) (R : ℕ → Space Ω H → Bool) (w : Space Ω H) : Bool × Bool := by
  classical
  exact (decide (i < length H R (veto H) w),R i w)

theorem feature_measurable (H i : ℕ) (R : ℕ → Space Ω H → Bool) (hR : ∀ k, Measurable (R k)) :
    Measurable (feature H i R) := by
  classical
  apply Measurable.prodMk _ (hR i)
  apply measurable_to_bool
  convert measurableSet_lt (f := fun _ : Space Ω H => i) measurable_const
    (measurable_length H _ _ hR (measurable_veto H)) using 1
  ext w
  simp

theorem feature_fill (H i : ℕ) (R : ℕ → Space Ω H → Bool) (ha : Adapted H R) (w : Space Ω H) :
    feature H i R (fill H i (fun k : past H i => w k)) = feature H i R w := by
  classical
  simp only [feature,alive_fill H i R ha w,ha i _ w (fun k hk => fill_at H i w k hk)]

/-- Independent stream coordinates derive, rather than assume, fresh-veto independence. -/
theorem feature_independent (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H i : ℕ} (hH : 2 ≤ H) (hi : i < H) (ε : unitInterval)
    (R : ℕ → Space Ω H → Bool) (hR : ∀ k, Measurable (R k)) (ha : Adapted H R) :
    IndepFun (feature H i R) (draw H i) (law μ H ε) := by
  classical
  have := Fresh.draw_probability hH ε
  let j : Fin (H+1) := ⟨i+1,by omega⟩
  have ind : iIndepFun (fun k (w : Space Ω H) => w k) (law μ H ε) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have dis : Disjoint (past H i) ({j} : Finset (Fin (H+1))) := by simp [past,j]
  have h := ind.indepFun_finset (past H i) {j} dis (fun _ => measurable_pi_apply _)
  have hf := h.comp ((feature_measurable H i R hR).comp (fill_measurable H i))
    ((measurable_pi_apply (⟨j,by simp⟩ : ({j}:Finset (Fin (H+1))))).snd)
  unfold draw
  simp only [dif_pos (by omega : i+1 < H+1)]
  simpa only [Function.comp_def,feature_fill H i R ha,j] using hf

/-- Each actual stream draw has exactly the paper's Bernoulli/uniform product law. -/
theorem draw_map (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H i : ℕ} (hH : 2 ≤ H) (hi : i < H) (ε : unitInterval) :
    (law μ H ε).map (draw H i) = Fresh.draw H ε := by
  have := Fresh.draw_probability hH ε
  have h := (measurePreserving_eval (fun _ : Fin (H+1) => μ.prod (Fresh.draw H ε))
    (⟨i+1,by omega⟩ : Fin (H+1))).map_eq
  have hd : draw (Ω := Ω) H i = Prod.snd ∘ Function.eval (⟨i+1,by omega⟩ : Fin (H+1)) := by
    funext w; simp [draw,show i+1 < H+1 by omega,Function.comp_def]
  rw [hd,← Measure.map_map measurable_snd (measurable_pi_apply _)]
  change ((Measure.pi _).map _).map Prod.snd = _
  rw [h,Measure.map_snd_prod,measure_univ,one_smul]
/-- Feedback's exact transition-event law for the constructed capped policy.
The decision can use the full sampled pool and every previous veto draw. -/
theorem transition_law (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H i : ℕ} (hH : 2 ≤ H) (hi : i+1 < H) (ε : unitInterval)
    (R : ℕ → Space Ω H → Bool) (hR : ∀ k, Measurable (R k)) (ha : Adapted H R) :
    let P := law μ H ε
    let T := length H R (veto H)
    P.real (Policy.alive T (i+1)) =
      (P.prod (Fresh.draw H ε)).real
        ((Policy.alive T i ×ˢ (Set.univ : Set (Bool × ℕ))) ∩
          Fresh.continueEvent {w | R i w = true} H (i+1)) := by
  classical
  have := Fresh.draw_probability hH ε
  have : IsProbabilityMeasure (law μ H ε) := by unfold law; infer_instance
  dsimp only
  let E : Set ((Bool × Bool) × (Bool × ℕ)) :=
    {p | p.1.1 = true ∧ (p.1.2 = false ∨ p.2 ∈ Fresh.above H (i+1))}
  have me : MeasurableSet E := (Set.to_countable E).measurableSet
  have mf := feature_measurable H i R hR
  have md := measurable_draw (Ω := Ω) H i
  have hmap := (feature_independent μ hH (by omega : i < H) ε R hR ha).map_prod_eq_prod_map_map
    mf.aemeasurable md.aemeasurable
  rw [draw_map μ hH (by omega) ε] at hmap
  have hp : ((law μ H ε).prod (Fresh.draw H ε)).map
      (fun p : Space Ω H × (Bool × ℕ) => (feature H i R p.1,p.2)) =
      ((law μ H ε).map (feature H i R)).prod (Fresh.draw H ε) := by
    have h := (Measure.map_prod_map (law μ H ε) (Fresh.draw H ε) mf measurable_id).symm
    have e : Prod.map (feature H i R) (id : (Bool × ℕ) → (Bool × ℕ)) =
        (fun p : Space Ω H × (Bool × ℕ) => (feature H i R p.1,p.2)) := by
      funext p
      rcases p with ⟨w,d⟩
      rfl
    rw [e,Measure.map_id] at h
    exact h
  have ea : Policy.alive (length H R (veto H)) (i+1) =
      (fun w => (feature H i R w,draw H i w)) ⁻¹' E := by
    ext w
    simp only [Policy.alive,Set.mem_setOf_eq,Set.mem_preimage,E,feature,decide_eq_true_eq]
    rw [alive_succ hi]
    simp only [veto,decide_eq_true_eq]
  have eb : (Policy.alive (length H R (veto H)) i ×ˢ (Set.univ : Set (Bool × ℕ))) ∩
      Fresh.continueEvent {w | R i w = true} H (i+1) =
      (fun p : Space Ω H × (Bool × ℕ) => (feature H i R p.1,p.2)) ⁻¹' E := by
    ext p
    simp [Policy.alive,Fresh.continueEvent,E,feature,Bool.not_eq_true]
  rw [ea,eb,Measure.real,Measure.real]
  congr 1
  have mp : Measurable (fun p : Space Ω H × (Bool × ℕ) => (feature H i R p.1,p.2)) :=
    (mf.comp measurable_fst).prodMk measurable_snd
  rw [← Measure.map_apply (mf.prodMk md) me,← Measure.map_apply mp me,hmap,hp]

/-- Positive exploration gives positive reach at every depth below the cap,
including for base decisions depending on previous veto draws. -/
theorem positive_reach (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H : ℕ} (hH : 2 ≤ H) (ε : unitInterval) (he : 0 < (ε:ℝ))
    (R : ℕ → Space Ω H → Bool) (hR : ∀ i, Measurable (R i)) (ha : Adapted H R)
    (i : ℕ) (hi : i < H) : 0 < (law μ H ε).real (Policy.alive (length H R (veto H)) i) := by
  have := Fresh.draw_probability hH ε
  have : IsProbabilityMeasure (law μ H ε) := by unfold law; infer_instance
  have floor := Fresh.stopping_floor (law μ H ε) hH ε _ (measurable_length H R _ hR (measurable_veto H))
    (length_pos H R _) (length_cap (by omega) R _) (fun j => {w | R j w = true})
    (fun j => (hR j) (measurableSet_singleton true)) (fun j hj => transition_law μ hH hj ε R hR ha)
  apply lt_of_lt_of_le _ (floor.1 i hi)
  apply Finset.prod_pos
  intro j hj
  have jH : 0 < H-(j+1) := by have := mem_range.mp hj; omega
  exact div_pos (mul_pos he (Nat.cast_pos.mpr jH)) (Nat.cast_pos.mpr (by omega))

section Winner
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The actual base rule requests a halt exactly at a positive winner logit. -/
def winnerRequest {H : ℕ} (q : ℕ → ι → Space Ω H → ℝ) (J : ℕ → Space Ω H → ι)
    (i : ℕ) (w : Space Ω H) : Bool := decide (0 < q i (J i w) w)

/-- Residency of the constructed first accepted winner halt, for any measurable pool
history available before the current veto. No transition probability is a premise. -/
theorem winner_residency (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H : ℕ} (hH : 2 ≤ H) (ε : unitInterval)
    (q : ℕ → ι → Space Ω H → ℝ) (C : ℕ → ι → Space Ω H → Bool) (J : ℕ → Space Ω H → ι)
    (mr : ∀ i, MeasurableSet (Feedback.requests (q i) (J i)))
    (ha : Adapted H (winnerRequest q J))
    (mm : ∀ i, MeasurableSet {w | C i (J i w) w = true ∧ q i (J i w) w ≤ 0})
    (reg : ∀ i, 0 < (law μ H ε).real (Policy.alive (length H (winnerRequest q J) (veto H)) i) →
      ∀ k, Integrable (fun w => Halting.logitLoss (q i k w) (C i k w))
        (Feedback.reached (law μ H ε) (length H (winnerRequest q J) (veto H)) i)) :
    let P := law μ H ε
    let T := length H (winnerRequest q J) (veto H)
    let c := fun i => 1 - (1-Halting.veto (ε:ℝ) H i) *
      Feedback.signal (Feedback.reached P T i) (q i) (C i) (J i)
    (∀ i, i+1 < H → 0 < P.real (Policy.alive T i) →
      P.real (Policy.alive T (i+1)) / P.real (Policy.alive T i) ≤ c i) ∧
    (∀ i < H, P.real (Policy.alive T i) ≤ Halting.survival c i) ∧
    (∫ w, (T w:ℝ) ∂P) ≤ ∑ i ∈ range H, Halting.survival c i := by
  classical
  have := Fresh.draw_probability hH ε
  have : IsProbabilityMeasure (law μ H ε) := by unfold law; infer_instance
  have mR (i : ℕ) : Measurable (winnerRequest q J i) := by
    apply measurable_to_bool
    convert mr i using 1
    ext w
    simp [winnerRequest,Feedback.requests]
  apply Feedback.stopped_residency (law μ H ε) hH ε _
    (measurable_length H _ _ mR (measurable_veto H)) (length_pos H _ _)
    (length_cap (by omega) _ _) q C J mr mm reg
  intro i hi
  simpa only [winnerRequest,decide_eq_true_eq,Feedback.requests] using
    transition_law μ hH hi ε (winnerRequest q J) mR ha
end Winner

end CoRe.Stopping





