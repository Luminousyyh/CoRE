import CoRe.Differential
import CoRe.Chain
import CoRe.Moments
import CoRe.Taylor

noncomputable section
open Finset MeasureTheory ProbabilityTheory
open scoped Matrix
namespace CoRe.Joint

/-- Euclidean coordinates of the joint high/low state, including all latent positions. -/
abbrev State (H L : Type*) [Fintype H] [Fintype L] := EuclideanSpace ℝ (H ⊕ L)
/-- All stage innovations occupy one Euclidean space, without any independence premise. -/
abbrev Noise (n : ℕ) (I : Type*) [Fintype I] := EuclideanSpace ℝ (Fin n × I)

variable {H L I : Type*} [Fintype H] [Fintype L] [Fintype I]
  [DecidableEq H] [DecidableEq L] [DecidableEq I]

def pack (h : EuclideanSpace ℝ H) (l : EuclideanSpace ℝ L) : State H L :=
  WithLp.toLp 2 (Sum.elim (fun i => h i) (fun i => l i))

@[simp] theorem pack_high (h : EuclideanSpace ℝ H) (l : EuclideanSpace ℝ L) (i : H) :
    pack h l (Sum.inl i) = h i := rfl
@[simp] theorem pack_low (h : EuclideanSpace ℝ H) (l : EuclideanSpace ℝ L) (i : L) :
    pack h l (Sum.inr i) = l i := rfl

/-- The actual projection from stacked noise to stage k. -/
def projection (n : ℕ) (k : Fin n) : Noise n I →L[ℝ] EuclideanSpace ℝ I :=
  ∑ i, (PiLp.proj 2 (fun _ : Fin n × I => ℝ) (k,i)).smulRight
    (EuclideanSpace.single i 1)

@[simp] theorem projection_apply (n : ℕ) (k : Fin n) (ξ : Noise n I) (i : I) :
    projection n k ξ i = ξ (k,i) := by
  simp [projection,PiLp.proj_apply,Pi.single_apply]

def stageNoise (n k : ℕ) : Noise n I →L[ℝ] EuclideanSpace ℝ I :=
  if h : k < n then projection n ⟨k,h⟩ else 0

@[simp] theorem stageNoise_apply (n k : ℕ) (hk : k < n) (ξ : Noise n I) (i : I) :
    stageNoise n k ξ i = ξ (⟨k,hk⟩,i) := by
  simp [stageNoise,hk]

/-- This is the displayed horizontal concatenation of propagated noise blocks. -/
def noiseGain (n : ℕ) (J : ℕ → State H L →L[ℝ] State H L)
    (G : ℕ → EuclideanSpace ℝ I →L[ℝ] State H L) : Noise n I →L[ℝ] State H L :=
  ∑ k ∈ range n, (Chain.propagate J (k+1) n).comp ((G k).comp (stageNoise n k))

/-- Specialization to actual joint Euclidean states and finite stacked innovations. -/
theorem full_derivative (n : ℕ)
    (F : ℕ → State H L × EuclideanSpace ℝ I → State H L)
    (J : ℕ → State H L →L[ℝ] State H L)
    (G : ℕ → EuclideanSpace ℝ I →L[ℝ] State H L) (x : State H L)
    (hf : ∀ k < n, HasFDerivAt (F k) ((J k).coprod (G k))
      (Chain.run F (stageNoise n) k (x,0),0)) :
    HasFDerivAt (Chain.run F (stageNoise n) n)
      ((Chain.propagate J 0 n).coprod (noiseGain n J G)) (x,0) := by
  simpa only [Chain.jac_blocks,noiseGain] using
    Chain.run_derivative_upto F (stageNoise n) J G x n hf

/-- Matrix representation with exactly the Euclidean coordinate convention. -/
def coordinates {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (T : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β) : Matrix β α ℝ :=
  Matrix.toEuclideanLin.symm T.toLinearMap

theorem coordinates_apply {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (T : EuclideanSpace ℝ α →L[ℝ] EuclideanSpace ℝ β) (x : EuclideanSpace ℝ α) (i : β) :
    T x i = (coordinates T *ᵥ (fun j => x j)) i := by
  have h := LinearEquiv.apply_symm_apply Matrix.toEuclideanLin T.toLinearMap
  exact (congrArg (fun f : EuclideanSpace ℝ α →ₗ[ℝ] EuclideanSpace ℝ β => f x i) h).symm

/-- Full B Sigma B transpose, retaining correlations across stages and coordinates. -/
theorem stacked_covariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ)
    (J : ℕ → State H L →L[ℝ] State H L)
    (G : ℕ → EuclideanSpace ℝ I →L[ℝ] State H L) (ξ : Ω → Noise n I)
    (hξ : ∀ i, MemLp (fun w => ξ w i) 2 μ) :
    Moments.covMatrix μ (fun w i => noiseGain n J G (ξ w) i) =
      coordinates (noiseGain n J G) * Moments.covMatrix μ (fun w i => ξ w i) *
        (coordinates (noiseGain n J G)).transpose := by
  simp_rw [coordinates_apply]
  exact Moments.linear_covariance μ _ _ hξ

/-- Cross-stage covariance terms remain present in the expanded joint noise gain. -/
theorem covariance_entry {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ)
    (J : ℕ → State H L →L[ℝ] State H L)
    (G : ℕ → EuclideanSpace ℝ I →L[ℝ] State H L) (ξ : Ω → Noise n I)
    (hξ : ∀ i, MemLp (fun w => ξ w i) 2 μ) (a b : H ⊕ L) :
    Moments.covMatrix μ (fun w i => noiseGain n J G (ξ w) i) a b =
      ∑ u, ∑ v, coordinates (noiseGain n J G) a u *
        Moments.covMatrix μ (fun w i => ξ w i) u v *
        coordinates (noiseGain n J G) b v := by
  rw [stacked_covariance μ n J G ξ hξ]
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [sum_comm]

/-- Taylor's local remainder on the same joint state and stacked-noise spaces. -/
theorem joint_remainder (n : ℕ) (f : State H L × Noise n I → State H L)
    (D : State H L × Noise n I → State H L × Noise n I →L[ℝ] State H L)
    (Q : State H L × Noise n I → State H L × Noise n I →L[ℝ]
      State H L × Noise n I →L[ℝ] State H L)
    (U : Set (State H L × Noise n I)) (x δ : State H L) (ξ : Noise n I)
    {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ p ∈ U, HasFDerivAt f (D p) p)
    (hq : ∀ p ∈ U, HasFDerivAt D (Q p) p)
    (seg : ∀ t ∈ Set.Icc (0:ℝ) 1, (x,0)+t • (δ,ξ) ∈ U)
    (hss : ∀ p ∈ U, ∀ a b : State H L, ‖Q p (a,0) (b,0)‖ ≤ C*‖a‖*‖b‖)
    (hsn : ∀ p ∈ U, ∀ (a : State H L) (b : Noise n I), ‖Q p (a,0) (0,b)‖ ≤ C*‖a‖*‖b‖)
    (hns : ∀ p ∈ U, ∀ (a : Noise n I) (b : State H L), ‖Q p (0,a) (b,0)‖ ≤ C*‖a‖*‖b‖)
    (hnn : ∀ p ∈ U, ∀ a b : Noise n I, ‖Q p (0,a) (0,b)‖ ≤ C*‖a‖*‖b‖)
    (fixed : f (x,0) = x) :
    ‖f (x+δ,ξ)-x-(D (x,0) (δ,0)+D (x,0) (0,ξ))‖ ≤
      C*(‖δ‖^2+‖δ‖*‖ξ‖+‖ξ‖^2) := by
  simpa only [fixed] using
    Taylor.local_mixed_remainder f D Q U x δ ξ hC hd hq seg hss hsn hns hnn

/-- Scaling the entire stacked noise preserves every correlation and scales covariance by sigma². -/
theorem scaled_noise_covariance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (σ : ℝ) (η : Ω → Noise n I) :
    Moments.covMatrix μ (fun w i => (σ • η w) i) =
      σ^2 • Moments.covMatrix μ (fun w i => η w i) := by
  ext i j
  change covariance (fun w => σ * η w i) (fun w => σ * η w j) μ =
    σ^2 * covariance (fun w => η w i) (fun w => η w j) μ
  rw [covariance_const_mul_left,covariance_const_mul_right]
  ring
end CoRe.Joint


