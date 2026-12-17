import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Tactic

/-! Local differentiability of the nonlinear map and covariance of its separate linear recursion. -/

noncomputable section
open Filter Set Matrix
open scoped Topology Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker RealInnerProductSpace

namespace CoRe.Linearization

section Covariance
variable {n : Type*} [Fintype n] [DecidableEq n]
abbrev Mat (n : Type*) := Matrix n n ℂ

def term (A Q : Mat n) (k : ℕ) : Mat n := A ^ k * Q * star (A ^ k)

theorem term_succ (A Q : Mat n) (k : ℕ) :
    term A Q (k+1) = A * term A Q k * star A := by
  simp only [term, pow_succ', star_mul, mul_assoc]

theorem covariance_iterates (A Q : Mat n) (S : ℕ → Mat n) (h0 : S 0 = 0)
    (hs : ∀ t, S (t+1) = A * S t * star A + Q) (t : ℕ) :
    S t = ∑ k ∈ Finset.range t, term A Q k := by
  induction t with
  | zero => simpa using h0
  | succ t ih =>
    rw [hs, ih, Finset.sum_range_succ', Finset.mul_sum, Finset.sum_mul]
    simp only [term_succ]
    simp [term]

/-- Gelfand's formula supplies a genuine geometric bound under spectral stability. -/
theorem spectral_power_bound (A : Mat n) (hρ : spectralRadius ℂ A < 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ᶠ k : ℕ in atTop, ‖A ^ k‖ ≤ r^k := by
  have hfin := (hρ.trans ENNReal.one_lt_top).ne
  have hlt : (spectralRadius ℂ A).toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top).mpr hρ
  obtain ⟨r, hr, hr1⟩ := exists_between hlt
  refine ⟨r, ENNReal.toReal_nonneg.trans hr.le, hr1, ?_⟩
  have hroot := (ENNReal.tendsto_toReal hfin).comp
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius A)
  have hreal : Tendsto (fun k : ℕ => ‖A ^ k‖ ^ (1 / (k:ℝ))) atTop
      (𝓝 (spectralRadius ℂ A).toReal) := by
    simpa [Function.comp_def, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)] using hroot
  filter_upwards [hreal.eventually_lt_const hr, eventually_ge_atTop 1] with k hk hk1
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  calc
    ‖A ^ k‖ = (‖A ^ k‖ ^ (1 / (k : ℝ))) ^ k := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hk0, Real.rpow_one]
    _ ≤ r ^ k := by gcongr

theorem stable_covariance (A Q : Mat n) (hQ : Q.PosSemidef) (hρ : spectralRadius ℂ A < 1) :
    Summable (term A Q) ∧ (∑' k, term A Q k).PosSemidef ∧
    (∑' k, term A Q k) = A * (∑' k, term A Q k) * star A + Q ∧
    ∀ S : Mat n, S = A * S * star A + Q → S = ∑' k, term A Q k := by
  obtain ⟨r, hr0, hr1, hge⟩ := spectral_power_bound A hρ
  have hs : Summable (term A Q) := by
    apply Summable.of_norm_bounded_eventually_nat
      ((summable_geometric_of_lt_one hr0 hr1).mul_right ‖Q‖)
    filter_upwards [hge] with k hk
    have h1 : ‖A^k‖ ≤ 1 := hk.trans (pow_le_one₀ hr0 hr1.le)
    calc
      ‖term A Q k‖ ≤ ‖A ^ k‖ * ‖Q‖ * ‖star (A^k)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ r ^ k * ‖Q‖ * 1 := by rw [norm_star]; gcongr
      _ = r ^ k * ‖Q‖ := mul_one _
  have hp : (∑' k, term A Q k).PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    exact tsum_nonneg (fun k => (hQ.mul_mul_conjTranspose_same (A^k)).nonneg)
  have hfix : (∑' k, term A Q k) = A * (∑' k, term A Q k) * star A + Q := by
    calc
      _ = term A Q 0 + ∑' k, term A Q (k + 1) := hs.tsum_eq_zero_add
      _ = _ := by
        simp only [term_succ]
        rw [(hs.mul_left A).tsum_mul_right, hs.tsum_mul_left, add_comm]
        simp [term]
  refine ⟨hs, hp, hfix, ?_⟩
  intro S hS
  let D := S - ∑' k, term A Q k
  have hD : D = A * D * star A := by
    dsimp [D]
    conv_lhs => rw [hS, hfix]
    noncomm_ring
  have hIter (k : ℕ) : A ^ k * D * star (A^k) = D := by
    induction k with
    | zero => simp
    | succ k ih =>
      change term A D (k+1) = D
      rw [term_succ, show term A D k = D from ih, ← hD]
  have hzero : Tendsto (fun k : ℕ => A^k) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall (fun k => norm_nonneg _)) hge
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1)
  have lim := (hzero.mul_const D).mul hzero.star
  have hd0 : D = 0 := by
    apply tendsto_nhds_unique (tendsto_const_nhds (x := D) (f := (atTop : Filter ℕ)))
    simpa only [hIter, zero_mul, star_zero, mul_zero] using lim
  exact sub_eq_zero.mp hd0

def projection (S : Mat n) (v : n → ℂ) : ℂ := star v ⬝ᵥ (S *ᵥ v)

theorem projection_congruence (A S : Mat n) (v : n → ℂ) :
    projection (A * S * star A) v = projection S ((star A) *ᵥ v) := by
  simp only [projection, Matrix.star_eq_conjTranspose, Matrix.star_mulVec,
    Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]

theorem projection_smul (S : Mat n) (v : n → ℂ) (z : ℂ) :
    projection S (z • v) = (‖z‖ : ℂ)^2 * projection S v := by
  simp only [projection, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, ← mul_assoc]
  rw [← Complex.conj_mul']
  change z * star z * _ = star z * z * _
  ring

/-- The left eigenmode is represented by a right eigenvector of the adjoint. -/
theorem lyapunov_eigenmode (A Q S : Mat n) (v : n → ℂ) (z : ℂ)
    (hv : star A *ᵥ v = z • v) (hS : S = A * S * star A + Q) :
    ((‖z‖ : ℂ)^2 - 1) * projection S v = -projection Q v := by
  have h := congrArg (fun M => projection M v) hS
  change projection S v = projection (A * S * star A + Q) v at h
  have hadd (X Y : Mat n) : projection (X+Y) v = projection X v + projection Y v := by
    simp [projection, Matrix.add_mulVec, dotProduct_add]
  rw [hadd, projection_congruence, hv, projection_smul] at h
  linear_combination -h

theorem neutral_excited_impossible (A Q : Mat n) (v : n → ℂ) (z : ℂ)
    (hv : star A *ᵥ v = z • v) (hz : ‖z‖ = 1) (he : projection Q v ≠ 0) :
    ¬ ∃ S : Mat n, S = A * S * star A + Q := by
  rintro ⟨S, hS⟩
  have h := lyapunov_eigenmode A Q S v z hv hS
  simp [hz, he] at h

theorem expanding_excited_impossible (A Q : Mat n) (v : n → ℂ) (z : ℂ)
    (hv : star A *ᵥ v = z • v) (hz : 1 < ‖z‖) (he : 0 < (projection Q v).re) :
    ¬ ∃ S : Mat n, S.PosSemidef ∧ S = A * S * star A + Q := by
  rintro ⟨S, hpsd, hS⟩
  have h := congrArg Complex.re (lyapunov_eigenmode A Q S v z hv hS)
  have hn : 0 ≤ (projection S v).re := (hpsd.dotProduct_mulVec_nonneg v).1
  simp [Complex.mul_re, sq] at h
  nlinarith [mul_nonneg (show 0 ≤ ‖z‖ * ‖z‖ - 1 by nlinarith) hn]

theorem scalar_expanding_solution (a q : ℝ) (ha : 1 < a^2) (hq : 0 < q) :
    (∀ s, s = a^2*s+q ↔ s = -q / (a^2-1)) ∧ -q / (a^2-1) < 0 := by
  refine ⟨?_, div_neg_of_neg_of_pos (neg_lt_zero.mpr hq) (by linarith)⟩
  intro s
  rw [eq_div_iff (by linarith : a^2-1 ≠ 0)]
  constructor <;> intro h <;> linarith [mul_comm s (a^2), mul_sub s (a^2) 1]

theorem neutral_nonunique (S : Mat n) : S = 1 * S * star 1 + 0 := by simp

/-- Column vectorization with real drift. -/
theorem lyapunov_vec {A S Q : Matrix n n ℝ} :
    S = A * S * Aᵀ + Q ↔ (1 - A ⊗ₖ A) *ᵥ S.vec = Q.vec := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.kronecker_mulVec_vec]
  constructor
  · intro h
    ext ⟨j,i⟩
    have e := congrFun (congrFun h i) j
    simpa [sub_eq_iff_eq_add', add_comm] using e
  · intro h
    ext i j
    have e := congrFun h (j,i)
    simpa [sub_eq_iff_eq_add', add_comm] using e

theorem lyapunov_unique_iff_invertible (A Q : Matrix n n ℝ) :
    (∃! S, S = A*S*Aᵀ+Q) ↔ IsUnit (1 - A ⊗ₖ A) := by
  let K := (1 - A ⊗ₖ A)
  let unvec (v : n × n → ℝ) : Matrix n n ℝ := fun i j => v (j,i)
  have hv (v : n × n → ℝ) : (unvec v).vec = v := by ext ⟨j,i⟩; rfl
  constructor
  · rintro ⟨S, hS, hu⟩
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro x y hxy
    have heq : K *ᵥ (x-y+S.vec) = Q.vec := by
      rw [Matrix.mulVec_add, Matrix.mulVec_sub, hxy, sub_self, zero_add, ← lyapunov_vec.mp hS]
    have hu' := hu (unvec (x-y+S.vec)) (lyapunov_vec.mpr (by rwa [hv]))
    have he := congrArg Matrix.vec hu'
    rw [hv] at he
    exact sub_eq_zero.mp (add_right_cancel (by simpa using he : x - y + S.vec = 0 + S.vec))
  · intro h
    obtain ⟨v,hv'⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr h Q.vec
    refine ⟨unvec v, lyapunov_vec.mpr (by rwa [hv]), ?_⟩
    intro S hS
    have eq := Matrix.mulVec_injective_iff_isUnit.mpr h ((lyapunov_vec.mp hS).trans hv'.symm)
    ext i j
    exact congrFun eq (j,i)

end Covariance

end CoRe.Linearization

