import CoRe.Linearization
import Mathlib.Probability.Moments.Covariance

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ProbabilityTheory Matrix BigOperators

namespace CoRe.Moments
variable {Ω ι κ ν : Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ] [Fintype ν]
variable (μ : Measure Ω) [IsProbabilityMeasure μ]

def covMatrix (X : Ω → ι → ℝ) : Matrix ι ι ℝ :=
  fun i j => covariance (fun w => X w i) (fun w => X w j) μ

theorem linear_L2 (A : Matrix κ ι ℝ) (X : Ω → ι → ℝ)
    (hX : ∀ i, MemLp (fun w => X w i) 2 μ) (i : κ) :
    MemLp (fun w => (A *ᵥ X w) i) 2 μ :=
  memLp_finsetSum univ (fun j _ => (hX j).const_mul (A i j))

theorem linear_covariance (A : Matrix κ ι ℝ) (X : Ω → ι → ℝ)
    (hX : ∀ i, MemLp (fun w => X w i) 2 μ) :
    covMatrix μ (fun w => A *ᵥ X w) = A * covMatrix μ X * Aᵀ := by
  ext i j
  change covariance (fun w => ∑ s, A i s*X w s) (fun w => ∑ t, A j t*X w t) μ = _
  rw [covariance_fun_sum_fun_sum (fun s => (hX s).const_mul (A i s)) (fun t => (hX t).const_mul (A j t))]
  simp only [covariance_const_mul_left,covariance_const_mul_right,Matrix.mul_apply,Matrix.transpose_apply,
    Finset.sum_mul,covMatrix]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  ring

theorem independent_update (A : Matrix κ ι ℝ) (B : Matrix κ ν ℝ) (X : Ω → ι → ℝ) (Z : Ω → ν → ℝ)
    (hX : ∀ i, MemLp (fun w => X w i) 2 μ) (hZ : ∀ i, MemLp (fun w => Z w i) 2 μ)
    (ind : IndepFun X Z μ) :
    covMatrix μ (fun w => A *ᵥ X w + B *ᵥ Z w) =
      A * covMatrix μ X * Aᵀ + B * covMatrix μ Z * Bᵀ := by
  rw [←linear_covariance μ A X hX,←linear_covariance μ B Z hZ]
  ext i j
  let f (j : κ) (w : Ω) := (A *ᵥ X w) j
  let g (j : κ) (w : Ω) := (B *ᵥ Z w) j
  have fi := linear_L2 μ A X hX
  have gi := linear_L2 μ B Z hZ
  have sep (i j : κ) : IndepFun (f i) (g j) μ := by
    exact ind.comp (φ := fun x => (A *ᵥ x) i) (ψ := fun x => (B *ᵥ x) j)
      (by unfold Matrix.mulVec dotProduct; fun_prop) (by unfold Matrix.mulVec dotProduct; fun_prop)
  change covariance (f i+g i) (f j+g j) μ = covariance (f i) (f j) μ + covariance (g i) (g j) μ
  rw [covariance_add_left (fi i) (gi i) ((fi j).add (gi j)),covariance_add_right (fi i) (fi j) (gi j),
    covariance_add_right (gi i) (fi j) (gi j),(sep i j).covariance_eq_zero (fi i) (gi j),
    (sep j i).symm.covariance_eq_zero (gi i) (fi j)]
  ring

/-- Covariance of the stochastic recursion, computed from each path's true
law. Independence between state and current innovations kills the cross
terms, and the innovation need not have independent coordinates. -/
theorem actual_recursion [DecidableEq ι] (A : Matrix ι ι ℝ) (B : Matrix ι ν ℝ)
    (X : ℕ → Ω → ι → ℝ) (Z : ℕ → Ω → ν → ℝ) (S : Matrix ν ν ℝ)
    (hX0 : ∀ i, MemLp (fun w => X 0 w i) 2 μ) (initialCov : covMatrix μ (X 0) = 0)
    (hZ : ∀ t i, MemLp (fun w => Z t w i) 2 μ)
    (hind : ∀ t, IndepFun (X t) (Z t) μ) (hzCov : ∀ t, covMatrix μ (Z t) = S)
    (step : ∀ t w, X (t+1) w = A *ᵥ X t w + B *ᵥ Z t w) (t : ℕ) :
    covMatrix μ (X t) = ∑ k ∈ range t, A^k * (B*S*Bᵀ) * (A^k)ᵀ := by
  have hX (k : ℕ) (i : ι) : MemLp (fun w => X k w i) 2 μ := by
    induction k generalizing i with
    | zero => exact hX0 i
    | succ k ih =>
      simp_rw [step]
      exact (linear_L2 μ A _ ih i).add (linear_L2 μ B _ (hZ k) i)
  induction t with
  | zero => simpa using initialCov
  | succ t ih =>
    rw [show X (t+1) = _ from funext (step t),independent_update μ A B _ _ (hX t) (hZ t) (hind t),hzCov,ih,
      sum_range_succ',Finset.mul_sum,Finset.sum_mul]
    simp only [pow_succ' A,Matrix.transpose_mul,Matrix.mul_assoc]
    simp
end CoRe.Moments
