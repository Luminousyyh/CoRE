import CoRe.Moments
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance

noncomputable section
open MeasureTheory ProbabilityTheory Finset
open scoped Matrix
namespace CoRe.Sampled

/-- Any measurable function of the past tuple is independent of the next joint draw. -/
theorem past_independent {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
    (μ : Measure Ω) (Z : ℕ → Ω → V) (hZ : ∀ k, Measurable (Z k))
    (hi : iIndepFun Z μ) (n : ℕ) :
    IndepFun (fun w (k : (range n : Finset ℕ)) => Z k w) (Z n) μ := by
  have hd : Disjoint (range n) ({n} : Finset ℕ) := by simp
  have h := hi.indepFun_finset (range n) {n} hd hZ
  simpa only [Function.comp_def,id_eq] using h.comp measurable_id
    (measurable_pi_apply (⟨n,by simp⟩ : ({n} : Finset ℕ)))

variable {ι ν : Type*} [Fintype ι] [Fintype ν]

def linearPath (A : Matrix ι ι ℝ) (B : Matrix ι ν ℝ) (x : ι → ℝ)
    (z : ℕ → ν → ℝ) : ℕ → ι → ℝ
  | 0 => x
  | n+1 => A *ᵥ linearPath A B x z n + B *ᵥ z n

theorem path_congr (A : Matrix ι ι ℝ) (B : Matrix ι ν ℝ) (x : ι → ℝ)
    (z y : ℕ → ν → ℝ) (n : ℕ) (h : ∀ k < n, z k = y k) :
    linearPath A B x z n = linearPath A B x y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [linearPath,ih (fun k hk => h k (by omega)),h n (by omega)]

theorem path_measurable {Ω : Type*} [MeasurableSpace Ω]
    (A : Matrix ι ι ℝ) (B : Matrix ι ν ℝ) (x : ι → ℝ)
    (Z : ℕ → Ω → ν → ℝ) (hZ : ∀ k, Measurable (Z k)) (n : ℕ) :
    Measurable (fun w => linearPath A B x (fun k => Z k w) n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [linearPath]
    apply measurable_pi_lambda
    intro i
    exact (Finset.measurable_sum _ (fun j _ => (measurable_const.mul ((measurable_pi_apply j).comp ih)))).add
      (Finset.measurable_sum _ (fun j _ => measurable_const.mul ((measurable_pi_apply j).comp (hZ n))))

/-- The current state of the sampled recursion is independent of its fresh innovation.
The initial state is deterministic; coordinates of each innovation may be correlated. -/
theorem state_independent {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (A : Matrix ι ι ℝ) (B : Matrix ι ν ℝ) (x : ι → ℝ)
    (Z : ℕ → Ω → ν → ℝ) (hZ : ∀ k, Measurable (Z k))
    (hi : iIndepFun Z μ) (n : ℕ) :
    IndepFun (fun w => linearPath A B x (fun k => Z k w) n) (Z n) μ := by
  let extend (p : ↥(range n) → ν → ℝ) (k : ℕ) : ν → ℝ :=
    if hk : k < n then p ⟨k,mem_range.mpr hk⟩ else 0
  have hm (k : ℕ) : Measurable (fun p => extend p k) := by
    dsimp [extend]
    split_ifs with hk
    · exact measurable_pi_apply _
    · exact measurable_const
  have h := (past_independent μ Z hZ hi n).comp
    (path_measurable A B x (fun k p => extend p k) hm n) measurable_id
  have he (w : Ω) : linearPath A B x (extend (fun k : (range n : Finset ℕ) => Z k w)) n =
      linearPath A B x (fun k => Z k w) n := by
    apply path_congr
    intro k hk
    simp [extend,hk]
  simpa only [Function.comp_def,id_eq,he] using h

/-- Covariance of the actual recursion from independent innovations, with no hind premise. -/
theorem recursion_covariance {Ω : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Matrix ι ι ℝ) (B : Matrix ι ν ℝ) (x : ι → ℝ)
    (Z : ℕ → Ω → ν → ℝ) (hZ : ∀ k, Measurable (Z k))
    (hi : iIndepFun Z μ) (hL2 : ∀ k i, MemLp (fun w => Z k w i) 2 μ)
    (S : Matrix ν ν ℝ) (hS : ∀ k, Moments.covMatrix μ (Z k) = S) (n : ℕ) :
    Moments.covMatrix μ (fun w => linearPath A B x (fun k => Z k w) n) =
      ∑ k ∈ range n, A^k * (B*S*B.transpose) * (A^k).transpose := by
  apply Moments.actual_recursion μ A B
    (fun t w => linearPath A B x (fun k => Z k w) t) Z S
  · intro i; exact memLp_const (x i)
  · ext i j; simp [Moments.covMatrix,linearPath]
  · exact hL2
  · exact state_independent μ A B x Z hZ hi
  · exact hS
  · intro t w; rfl

/-- Zero covariance permits a random initial representative. Its coordinates agree
almost surely with their means on a common event. -/
theorem initial_ae_constant {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → ι → ℝ) (hX : ∀ i, MemLp (fun w => X w i) 2 μ)
    (h0 : Moments.covMatrix μ X = 0) :
    ∀ᵐ w ∂μ, X w = fun i => ∫ u, X u i ∂μ := by
  have each (i : ι) : ∀ᵐ w ∂μ, X w i = ∫ u, X u i ∂μ := by
    apply ae_eq_integral_of_variance_eq_zero (hX i)
    rw [← covariance_self (hX i).aemeasurable]
    exact congrFun (congrFun h0 i) i
  filter_upwards [ae_all_iff.2 each] with w hw
  exact funext hw

/-- Literal zero-initial-covariance formulation on any probability space.
The optional null-set variation in the initialization needs no independence
assumption of its own. -/
theorem zero_covariance_recursion {Ω : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Matrix ι ι ℝ) (B : Matrix ι ν ℝ) (X : Ω → ι → ℝ)
    (hX : ∀ i, MemLp (fun w => X w i) 2 μ) (h0 : Moments.covMatrix μ X = 0)
    (Z : ℕ → Ω → ν → ℝ) (hZ : ∀ k, Measurable (Z k))
    (hi : iIndepFun Z μ) (hL2 : ∀ k i, MemLp (fun w => Z k w i) 2 μ)
    (S : Matrix ν ν ℝ) (hS : ∀ k, Moments.covMatrix μ (Z k) = S) (n : ℕ) :
    Moments.covMatrix μ (fun w => linearPath A B (X w) (fun k => Z k w) n) =
      ∑ k ∈ range n, A^k * (B*S*B.transpose) * (A^k).transpose := by
  refine Moments.actual_recursion μ A B
    (fun t w => linearPath A B (X w) (fun k => Z k w) t) Z S hX h0 hL2 ?_ hS (fun _ _ => rfl) n
  intro t
  apply (state_independent μ A B (fun i => ∫ u, X u i ∂μ) Z hZ hi t).congr _ Filter.EventuallyEq.rfl
  filter_upwards [initial_ae_constant μ X hX h0] with w hw
  simp only [hw]

/-- The actual covariance matrix is positive semidefinite for joint L²
innovations, even with unrestricted correlations among their coordinates. -/
theorem covariance_posSemidef {Ω : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ι → ℝ)
    (hZ : ∀ i, MemLp (fun w => Z w i) 2 μ) : (Moments.covMatrix μ Z).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · apply Matrix.IsHermitian.ext
    intro i j; exact covariance_comm ..
  · intro v
    let P : Matrix Unit ι ℝ := fun _ j => v j
    have h := congrFun (congrFun (Moments.linear_covariance μ P Z hZ) ()) ()
    have hm := Moments.linear_L2 μ P Z hZ ()
    change covariance (fun w => (P *ᵥ Z w) ()) (fun w => (P *ᵥ Z w) ()) μ = _ at h
    rw [covariance_self hm.aemeasurable,Matrix.mul_assoc] at h
    have hpos := variance_nonneg (fun w => (P *ᵥ Z w) ()) μ
    rw [h] at hpos
    change 0 ≤ ∑ i, v i * ∑ j, Moments.covMatrix μ Z i j * v j at hpos
    simpa only [Matrix.mulVec,dotProduct,Pi.star_apply,star_trivial] using hpos

end CoRe.Sampled


