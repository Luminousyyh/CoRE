import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic

noncomputable section
open Finset
namespace CoRe.Chain
variable {E N Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def run (F : ℕ → E × N → E) (e : ℕ → Z →L[ℝ] N) : ℕ → E × Z → E
  | 0, p => p.1
  | n+1, p => F n (run F e n p,e n p.2)

theorem run_zero_congr (F F' : ℕ → E × N → E) (e : ℕ → Z →L[ℝ] N)
    (h : ∀ k x, F k (x,0) = F' k (x,0)) (n : ℕ) (x : E) :
    run F e n (x,0) = run F' e n (x,0) := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [run,map_zero,ih,h]

/-- Suffix product J_(b-1)...J_a, with the empty product equal to the identity. -/
def propagate (J : ℕ → E →L[ℝ] E) (a : ℕ) : ℕ → E →L[ℝ] E
  | 0 => ContinuousLinearMap.id ℝ E
  | b+1 => if a ≤ b then (J b).comp (propagate J a b) else ContinuousLinearMap.id ℝ E

@[simp] theorem propagate_diag (J : ℕ → E →L[ℝ] E) (n : ℕ) :
    propagate J n n = ContinuousLinearMap.id ℝ E := by
  cases n <;> simp [propagate]

def jac (J : ℕ → E →L[ℝ] E) (G : ℕ → N →L[ℝ] E)
    (e : ℕ → Z →L[ℝ] N) : ℕ → E × Z →L[ℝ] E
  | 0 => ContinuousLinearMap.fst ℝ E Z
  | n+1 => (J n).comp (jac J G e n) +
      (G n).comp ((e n).comp (ContinuousLinearMap.snd ℝ E Z))

/-- Derivative of an arbitrary number of stages on the joint state and stacked noise. -/
theorem run_derivative (F : ℕ → E × N → E) (e : ℕ → Z →L[ℝ] N)
    (J : ℕ → E →L[ℝ] E) (G : ℕ → N →L[ℝ] E) (x : E)
    (hf : ∀ n, HasFDerivAt (F n) ((J n).coprod (G n)) (run F e n (x,0),0)) (n : ℕ) :
    HasFDerivAt (run F e n) (jac J G e n) (x,0) := by
  induction n with
  | zero => exact (ContinuousLinearMap.fst ℝ E Z).hasFDerivAt
  | succ n ih =>
    have hn := (e n).hasFDerivAt.comp (x,0)
      ((ContinuousLinearMap.snd ℝ E Z).hasFDerivAt)
    have hp := ih.prodMk hn
    have hf' : HasFDerivAt (F n) ((J n).coprod (G n))
        (run F e n (x,0),e n (0:Z)) := by simpa using hf n
    convert! hf'.comp (x,0) hp using 1

/-- Closed form: each innovation derivative is propagated through every later stage. -/
theorem jac_expansion (J : ℕ → E →L[ℝ] E) (G : ℕ → N →L[ℝ] E)
    (e : ℕ → Z →L[ℝ] N) (n : ℕ) (p : E × Z) :
    jac J G e n p = propagate J 0 n p.1 +
      ∑ k ∈ range n, propagate J (k+1) n (G k (e k p.2)) := by
  induction n with
  | zero => simp [jac,propagate]
  | succ n ih =>
    simp only [jac,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,ih,map_add,map_sum]
    rw [sum_range_succ]
    simp only [propagate_diag,ContinuousLinearMap.id_apply]
    rw [propagate,if_pos (Nat.zero_le n)]
    have hs : (∑ k ∈ range n, J n (propagate J (k+1) n (G k (e k p.2)))) =
        ∑ k ∈ range n, propagate J (k+1) (n+1) (G k (e k p.2)) := by
      apply sum_congr rfl
      intro k hk
      rw [propagate,if_pos (by have := mem_range.mp hk; omega)]
      rfl
    rw [hs]
    simp [add_assoc]

/-- Finite-horizon version: regularity is required only at stages actually used. -/
theorem run_derivative_upto (F : ℕ → E × N → E) (e : ℕ → Z →L[ℝ] N)
    (J : ℕ → E →L[ℝ] E) (G : ℕ → N →L[ℝ] E) (x : E) (n : ℕ)
    (hf : ∀ k < n, HasFDerivAt (F k) ((J k).coprod (G k)) (run F e k (x,0),0)) :
    HasFDerivAt (run F e n) (jac J G e n) (x,0) := by
  induction n with
  | zero => exact (ContinuousLinearMap.fst ℝ E Z).hasFDerivAt
  | succ n ih =>
    have hn := (e n).hasFDerivAt.comp (x,0)
      ((ContinuousLinearMap.snd ℝ E Z).hasFDerivAt)
    have hp := (ih (fun k hk => hf k (by omega))).prodMk hn
    have hf' : HasFDerivAt (F n) ((J n).coprod (G n))
        (run F e n (x,0),e n (0:Z)) := by simpa using hf n (by omega)
    convert! hf'.comp (x,0) hp using 1

/-- The full derivative separates into the drift product and the block noise map. -/
theorem jac_blocks (J : ℕ → E →L[ℝ] E) (G : ℕ → N →L[ℝ] E)
    (e : ℕ → Z →L[ℝ] N) (n : ℕ) :
    jac J G e n = (propagate J 0 n).coprod
      (∑ k ∈ range n, (propagate J (k+1) n).comp ((G k).comp (e k))) := by
  apply ContinuousLinearMap.ext
  intro p
  simpa using jac_expansion J G e n p
end CoRe.Chain


