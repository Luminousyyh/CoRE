import CoRe.Joint
import Mathlib.Analysis.Calculus.Deriv.Abs

set_option maxHeartbeats 1000000
noncomputable section
open Finset
namespace CoRe.Architecture

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Coordinate selection between actual finite Euclidean spaces. -/
def select (f : β → α) : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β :=
  ∑ j, (PiLp.proj 2 (fun _ : α => ℝ) (f j)).smulRight (EuclideanSpace.single j 1)

@[simp] theorem select_apply (f : β → α) (x : EuclideanSpace ℝ α) (j : β) :
    select f x j = x (f j) := by
  simp [select,PiLp.proj_apply,Pi.single_apply]

/-- Embed one row or one high/low component into the joint state. -/
def embed (f : α → β) : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β :=
  ∑ j, (PiLp.proj 2 (fun _ : α => ℝ) j).smulRight (EuclideanSpace.single (f j) 1)

@[simp] theorem embed_apply (f : α → β) (x : EuclideanSpace ℝ α) (j : β) :
    embed f x j = ∑ k, if j = f k then x k else 0 := by
  simp [embed,PiLp.proj_apply,Pi.single_apply,ite_smul]

abbrev S (α : Type*) [Fintype α] := EuclideanSpace ℝ (α ⊕ α)

def high : S α →L[ℝ] EuclideanSpace ℝ α := select Sum.inl
def low : S α →L[ℝ] EuclideanSpace ℝ α := select Sum.inr

def join (h l : EuclideanSpace ℝ α) : S α := embed Sum.inl h + embed Sum.inr l

@[simp] theorem join_high (h l : EuclideanSpace ℝ α) (i : α) :
    join h l (Sum.inl i) = h i := by simp [join,embed_apply]
@[simp] theorem join_low (h l : EuclideanSpace ℝ α) (i : α) :
    join h l (Sum.inr i) = l i := by simp [join,embed_apply]
@[simp] theorem high_join (h l : EuclideanSpace ℝ α) : high (join h l) = h := by
  ext i; simp [high]
@[simp] theorem low_join (h l : EuclideanSpace ℝ α) : low (join h l) = l := by
  ext i; simp [low]

def lowStep (f : EuclideanSpace ℝ α → EuclideanSpace ℝ α) (e : EuclideanSpace ℝ α)
    (s : S α) : S α := join (high s) (f (low s + high s + e))
def highStep (f : EuclideanSpace ℝ α → EuclideanSpace ℝ α) (s : S α) : S α :=
  join (f (high s + low s)) (low s)

def lowJac (J : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α) : S α →L[ℝ] S α :=
  (embed Sum.inl).comp high + (embed Sum.inr).comp (J.comp (low+high))
def highJac (J : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α) : S α →L[ℝ] S α :=
  (embed Sum.inl).comp (J.comp (high+low)) + (embed Sum.inr).comp low

theorem lowStep_derivative (f : EuclideanSpace ℝ α → EuclideanSpace ℝ α)
    (e : EuclideanSpace ℝ α) (s : S α) (J : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α)
    (hf : HasFDerivAt f J (low s + high s + e)) : HasFDerivAt (lowStep f e) (lowJac J) s := by
  exact ((embed Sum.inl).hasFDerivAt.comp s high.hasFDerivAt).add
    ((embed Sum.inr).hasFDerivAt.comp s (hf.comp s ((low.hasFDerivAt.add high.hasFDerivAt).add_const e)))

theorem highStep_derivative (f : EuclideanSpace ℝ α → EuclideanSpace ℝ α)
    (s : S α) (J : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α)
    (hf : HasFDerivAt f J (high s + low s)) : HasFDerivAt (highStep f) (highJac J) s := by
  exact ((embed Sum.inl).hasFDerivAt.comp s (hf.comp s (high.hasFDerivAt.add low.hasFDerivAt))).add
    ((embed Sum.inr).hasFDerivAt.comp s low.hasFDerivAt)

/-- Exact deterministic cycle order: n low updates followed by one high update. -/
def post (f : EuclideanSpace ℝ α → EuclideanSpace ℝ α) (e : EuclideanSpace ℝ α)
    (n : ℕ) (s : S α) : S α := highStep f ((lowStep f e)^[n] s)

theorem iterate_low (f : EuclideanSpace ℝ α → EuclideanSpace ℝ α)
    (e : EuclideanSpace ℝ α) (n : ℕ) (h l : EuclideanSpace ℝ α) :
    (lowStep f e)^[n] (join h l) = join h (Dynamics.lowUpdates f e n h l) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih]
    simp [lowStep,Dynamics.lowUpdates,Function.iterate_succ_apply']

theorem post_order (f : EuclideanSpace ℝ α → EuclideanSpace ℝ α)
    (e : EuclideanSpace ℝ α) (n : ℕ) (h l : EuclideanSpace ℝ α) :
    post f e n (join h l) =
      join (f (h+Dynamics.lowUpdates f e n h l)) (Dynamics.lowUpdates f e n h l) := by
  simp [post,iterate_low,highStep]

/-- Derivative product through the explicitly ordered low updates. -/
def lowProduct (f : EuclideanSpace ℝ α → EuclideanSpace ℝ α) (e : EuclideanSpace ℝ α)
    (D : EuclideanSpace ℝ α → EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α)
    (s : S α) : ℕ → S α →L[ℝ] S α
  | 0 => ContinuousLinearMap.id ℝ (S α)
  | k+1 => (lowJac (D (low ((lowStep f e)^[k] s) + high ((lowStep f e)^[k] s) + e))).comp
      (lowProduct f e D s k)

def postJac (f : EuclideanSpace ℝ α → EuclideanSpace ℝ α) (e : EuclideanSpace ℝ α)
    (D : EuclideanSpace ℝ α → EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α)
    (n : ℕ) (s : S α) : S α →L[ℝ] S α :=
  (highJac (D (high ((lowStep f e)^[n] s) + low ((lowStep f e)^[n] s)))).comp
    (lowProduct f e D s n)

/-- Only the learned-block derivatives at actual noiseless intermediate inputs are premises. -/
def Regular (f : EuclideanSpace ℝ α → EuclideanSpace ℝ α) (e : EuclideanSpace ℝ α)
    (D : EuclideanSpace ℝ α → EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α)
    (n : ℕ) (s : S α) : Prop :=
  (∀ k < n, HasFDerivAt f (D (low ((lowStep f e)^[k] s) + high ((lowStep f e)^[k] s) + e))
    (low ((lowStep f e)^[k] s) + high ((lowStep f e)^[k] s) + e)) ∧
  HasFDerivAt f (D (high ((lowStep f e)^[n] s) + low ((lowStep f e)^[n] s)))
    (high ((lowStep f e)^[n] s) + low ((lowStep f e)^[n] s))

theorem lowProduct_derivative (f : EuclideanSpace ℝ α → EuclideanSpace ℝ α) (e : EuclideanSpace ℝ α)
    (D : EuclideanSpace ℝ α → EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α)
    (n : ℕ) (s : S α)
    (h : ∀ k < n, HasFDerivAt f (D (low ((lowStep f e)^[k] s) + high ((lowStep f e)^[k] s) + e))
      (low ((lowStep f e)^[k] s) + high ((lowStep f e)^[k] s) + e)) :
    HasFDerivAt ((lowStep f e)^[n]) (lowProduct f e D s n) s := by
  induction n with
  | zero => exact hasFDerivAt_id s
  | succ n ih =>
    have hn := lowStep_derivative f e ((lowStep f e)^[n] s) _ (h n (by omega))
    rw [Function.iterate_succ']
    simpa only [lowProduct] using
      hn.comp s (ih (fun k hk => h k (by omega)))

theorem post_derivative (f : EuclideanSpace ℝ α → EuclideanSpace ℝ α) (e : EuclideanSpace ℝ α)
    (D : EuclideanSpace ℝ α → EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ α)
    (n : ℕ) (s : S α) (h : Regular f e D n s) :
    HasFDerivAt (post f e n) (postJac f e D n s) s := by
  exact (highStep_derivative f _ _ h.2).comp s (lowProduct_derivative f e D n s h.1)

section Rows
variable {P I : Type*} [Fintype P] [Fintype I] [DecidableEq P] [DecidableEq I]

/-- RMS is applied separately to every latent-position row, as in the paper. -/
def rows (d ε : ℝ) (W : Matrix I I ℝ)
    (p : EuclideanSpace ℝ (P × I) × EuclideanSpace ℝ (P × I)) : EuclideanSpace ℝ (P × I) :=
  ∑ a : P, embed (fun i => (a,i))
    (Dynamics.rms d ε (Differential.rawInjection Differential.hadamard (Differential.rowMatrix W)
      (select (fun i => (a,i)) p.1,select (fun i => (a,i)) p.2)))

theorem rows_coordinate (d ε : ℝ) (W : Matrix I I ℝ)
    (z ξ : EuclideanSpace ℝ (P × I)) (a : P) (i : I) :
    rows d ε W (z,ξ) (a,i) =
      Dynamics.rms d ε (Differential.rawInjection Differential.hadamard (Differential.rowMatrix W)
        (select (fun j => (a,j)) z,select (fun j => (a,j)) ξ)) i := by
  simp [rows,embed_apply,ite_and]

def rowsJac (d ε : ℝ) (W : Matrix I I ℝ) (z : EuclideanSpace ℝ (P × I)) :
    EuclideanSpace ℝ (P × I) × EuclideanSpace ℝ (P × I) →L[ℝ] EuclideanSpace ℝ (P × I) :=
  ∑ a : P, (embed (fun i => (a,i))).comp
    (((Differential.rmsJac d ε (select (fun i => (a,i)) z)).comp
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ I)).coprod
        (Differential.hadamard.flip (Differential.rowMatrix W (select (fun i => (a,i)) z))))).comp
      (((select (fun i => (a,i))).comp (ContinuousLinearMap.fst ℝ _ _)).prod
        ((select (fun i => (a,i))).comp (ContinuousLinearMap.snd ℝ _ _))))

theorem rows_derivative {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) (W : Matrix I I ℝ)
    (z : EuclideanSpace ℝ (P × I)) : HasFDerivAt (rows d ε W) (rowsJac d ε W z) (z,0) := by
  unfold rows rowsJac
  apply HasFDerivAt.fun_sum
  intro a _
  let E := EuclideanSpace ℝ (P × I)
  let ph : E × E →L[ℝ] EuclideanSpace ℝ I × EuclideanSpace ℝ I :=
    ((select (fun i => (a,i))).comp (ContinuousLinearMap.fst ℝ E E)).prod
      ((select (fun i => (a,i))).comp (ContinuousLinearMap.snd ℝ E E))
  have h := Differential.injection_derivative hd he Differential.hadamard (Differential.rowMatrix W)
    (select (fun i => (a,i)) z)
  have hp := ph.hasFDerivAt (x := (z,0))
  have hc : HasFDerivAt (fun p => Dynamics.rms d ε
      (Differential.rawInjection Differential.hadamard (Differential.rowMatrix W) p))
      ((Differential.rmsJac d ε (select (fun i => (a,i)) z)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ I)).coprod
          (Differential.hadamard.flip (Differential.rowMatrix W (select (fun i => (a,i)) z))))) (ph (z,0)) := by
    simpa [ph] using h
  exact (embed (fun i => (a,i))).hasFDerivAt.comp (z,0) (hc.comp (z,0) hp)
/-- Both high and low rows are perturbed before any learned low update. -/
def inject (d ε : ℝ) (WH WL : Matrix I I ℝ) (p : S (P × I) × S (P × I)) : S (P × I) :=
  join (rows d ε WH (high p.1,high p.2)) (rows d ε WL (low p.1,low p.2))

def injectJac (d ε : ℝ) (WH WL : Matrix I I ℝ) (s : S (P × I)) :
    S (P × I) × S (P × I) →L[ℝ] S (P × I) :=
  (embed Sum.inl).comp ((rowsJac d ε WH (high s)).comp
    ((high.comp (ContinuousLinearMap.fst ℝ _ _)).prod (high.comp (ContinuousLinearMap.snd ℝ _ _)))) +
  (embed Sum.inr).comp ((rowsJac d ε WL (low s)).comp
    ((low.comp (ContinuousLinearMap.fst ℝ _ _)).prod (low.comp (ContinuousLinearMap.snd ℝ _ _))))

theorem inject_derivative {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) (WH WL : Matrix I I ℝ)
    (s : S (P × I)) : HasFDerivAt (inject d ε WH WL) (injectJac d ε WH WL s) (s,0) := by
  let U := S (P × I)
  let E := EuclideanSpace ℝ (P × I)
  let ph : U × U →L[ℝ] E × E :=
    (high.comp (ContinuousLinearMap.fst ℝ U U)).prod (high.comp (ContinuousLinearMap.snd ℝ U U))
  let pl : U × U →L[ℝ] E × E :=
    (low.comp (ContinuousLinearMap.fst ℝ U U)).prod (low.comp (ContinuousLinearMap.snd ℝ U U))
  have hh : HasFDerivAt (rows d ε WH) (rowsJac d ε WH (high s)) (ph (s,0)) := by
    simpa [ph] using rows_derivative hd he WH (high s)
  have hl : HasFDerivAt (rows d ε WL) (rowsJac d ε WL (low s)) (pl (s,0)) := by
    simpa [pl] using rows_derivative hd he WL (low s)
  have hh' := ((embed (Sum.inl : (P × I) → (P × I) ⊕ (P × I))).hasFDerivAt
    (x := rows d ε WH (ph (s,0)))).comp (s,0) (hh.comp (s,0) ph.hasFDerivAt)
  have hl' := ((embed (Sum.inr : (P × I) → (P × I) ⊕ (P × I))).hasFDerivAt
    (x := rows d ε WL (pl (s,0)))).comp (s,0) (hl.comp (s,0) pl.hasFDerivAt)
  convert! hh'.add hl' using 1

def cycle (d ε : ℝ) (WH WL : Matrix I I ℝ)
    (f : EuclideanSpace ℝ (P × I) → EuclideanSpace ℝ (P × I))
    (e : EuclideanSpace ℝ (P × I)) (n : ℕ) (p : S (P × I) × S (P × I)) : S (P × I) :=
  post f e n (inject d ε WH WL p)

def cycleJac (d ε : ℝ) (WH WL : Matrix I I ℝ)
    (f : EuclideanSpace ℝ (P × I) → EuclideanSpace ℝ (P × I)) (e : EuclideanSpace ℝ (P × I))
    (D : EuclideanSpace ℝ (P × I) → EuclideanSpace ℝ (P × I) →L[ℝ] EuclideanSpace ℝ (P × I))
    (n : ℕ) (s : S (P × I)) : S (P × I) × S (P × I) →L[ℝ] S (P × I) :=
  (postJac f e D n (inject d ε WH WL (s,0))).comp (injectJac d ε WH WL s)

theorem cycle_derivative {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) (WH WL : Matrix I I ℝ)
    (f : EuclideanSpace ℝ (P × I) → EuclideanSpace ℝ (P × I)) (e : EuclideanSpace ℝ (P × I))
    (D : EuclideanSpace ℝ (P × I) → EuclideanSpace ℝ (P × I) →L[ℝ] EuclideanSpace ℝ (P × I))
    (n : ℕ) (s : S (P × I)) (h : Regular f e D n (inject d ε WH WL (s,0))) :
    HasFDerivAt (cycle d ε WH WL f e n) (cycleJac d ε WH WL f e D n s) (s,0) := by
  exact (post_derivative f e D n _ h).comp (s,0) (inject_derivative hd he WH WL s)

/-- State and innovation derivatives are extracted from the proved joint derivative. -/
def statePart (L : S (P × I) × S (P × I) →L[ℝ] S (P × I)) : S (P × I) →L[ℝ] S (P × I) :=
  L.comp (ContinuousLinearMap.inl ℝ _ _)
def noisePart (L : S (P × I) × S (P × I) →L[ℝ] S (P × I)) : S (P × I) →L[ℝ] S (P × I) :=
  L.comp (ContinuousLinearMap.inr ℝ _ _)

theorem splitJac (L : S (P × I) × S (P × I) →L[ℝ] S (P × I)) :
    L = (statePart L).coprod (noisePart L) := by
  apply ContinuousLinearMap.ext
  rintro ⟨x,y⟩
  change L (x,y) = L (x,0) + L (0,y)
  rw [← map_add]
  simp

/-- The paper's complete supervision step, with r cycles and n low updates per cycle.
The implementation values r=3 and n=6 are included without a special case. -/
def step (d ε : ℝ) (WH WL : Matrix I I ℝ)
    (f : EuclideanSpace ℝ (P × I) → EuclideanSpace ℝ (P × I))
    (e : EuclideanSpace ℝ (P × I)) (n r : ℕ) :
    S (P × I) × Joint.Noise r ((P × I) ⊕ (P × I)) → S (P × I) :=
  Chain.run (fun _ => cycle d ε WH WL f e n) (Joint.stageNoise r) r

/-- All stage witnesses are discharged from learned-block derivatives and the actual
row injections, then every innovation is propagated through all later cycles. -/
theorem step_derivative {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) (WH WL : Matrix I I ℝ)
    (f : EuclideanSpace ℝ (P × I) → EuclideanSpace ℝ (P × I)) (e : EuclideanSpace ℝ (P × I))
    (D : EuclideanSpace ℝ (P × I) → EuclideanSpace ℝ (P × I) →L[ℝ] EuclideanSpace ℝ (P × I))
    (n r : ℕ) (s : S (P × I))
    (h : ∀ k < r, Regular f e D n (inject d ε WH WL
      (Chain.run (fun _ => cycle d ε WH WL f e n) (Joint.stageNoise r) k (s,0),0))) :
    let x := fun k => Chain.run (fun _ => cycle d ε WH WL f e n) (Joint.stageNoise r) k (s,0)
    let J := fun k => statePart (cycleJac d ε WH WL f e D n (x k))
    let G := fun k => noisePart (cycleJac d ε WH WL f e D n (x k))
    HasFDerivAt (step d ε WH WL f e n r)
      ((Chain.propagate J 0 r).coprod (Joint.noiseGain r J G)) (s,0) := by
  dsimp only
  apply Joint.full_derivative
  intro k hk
  rw [← splitJac]
  exact cycle_derivative hd he WH WL f e D n _ (h k hk)

/-- Every W disappears from the deterministic cycle, including both state channels. -/
theorem cycle_skeleton (d ε : ℝ) (WH WL WH' WL' : Matrix I I ℝ)
    (f : EuclideanSpace ℝ (P × I) → EuclideanSpace ℝ (P × I))
    (e : EuclideanSpace ℝ (P × I)) (n : ℕ) (s : S (P × I)) :
    cycle d ε WH WL f e n (s,0) = cycle d ε WH' WL' f e n (s,0) := by
  simp [cycle,inject,rows,Differential.rawInjection]

/-- Zero noise removes both matrices from the entire supervision step. -/
theorem step_skeleton (d ε : ℝ) (WH WL WH' WL' : Matrix I I ℝ)
    (f : EuclideanSpace ℝ (P × I) → EuclideanSpace ℝ (P × I))
    (e : EuclideanSpace ℝ (P × I)) (n r : ℕ) (s : S (P × I)) :
    step d ε WH WL f e n r (s,0) = step d ε WH' WL' f e n r (s,0) := by
  exact Chain.run_zero_congr (fun _ => cycle d ε WH WL f e n)
    (fun _ => cycle d ε WH' WL' f e n) (Joint.stageNoise r)
    (fun _ x => cycle_skeleton d ε WH WL WH' WL' f e n x) r s

end Rows

/-- A smooth composite does not by itself give the factor Jacobians: the outer
absolute value is evaluated at zero at the intermediate input of this example. -/
theorem smooth_composite_nondifferentiable_factor :
    ContDiff ℝ 2 ((abs : ℝ → ℝ) ∘ (fun x : ℝ => x^2)) ∧
    ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) ((fun x : ℝ => x^2) 0) := by
  have h : ((abs : ℝ → ℝ) ∘ (fun x : ℝ => x^2)) = (fun x : ℝ => x^2) := by
    funext x; exact abs_of_nonneg (sq_nonneg x)
  rw [h]
  exact ⟨contDiff_id.pow 2, by simpa using not_differentiableAt_abs_zero⟩

end CoRe.Architecture






