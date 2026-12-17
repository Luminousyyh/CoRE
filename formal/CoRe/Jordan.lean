import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic

/-! Noise-driven covariance of a projected critical Jordan block. -/

noncomputable section
open Filter Set Matrix Asymptotics
open scoped Topology Matrix MatrixOrder ComplexOrder BigOperators

namespace CoRe.Jordan

/-- Summing a nonnegative sequence with a positive power-law leading coefficient. -/
theorem partial_sum_theta (u : ℕ → ℝ) (p : ℕ) {c : ℝ} (hc : 0 < c)
    (hu : ∀ k, 0 ≤ u k)
    (hlim : Tendsto (fun k : ℕ => u k / (k:ℝ)^p) atTop (𝓝 c)) :
    (fun t => ∑ k ∈ Finset.range t, u k) =Θ[atTop] (fun t : ℕ => (t:ℝ)^(p+1)) := by
  have hb : ∀ᶠ k : ℕ in atTop,
      c/2 * (k:ℝ)^p ≤ u k ∧ u k ≤ (c+1)*(k:ℝ)^p := by
    filter_upwards [hlim.eventually_const_lt (show c/2<c by linarith),
      hlim.eventually_lt_const (show c<c+1 by linarith), eventually_ge_atTop 1] with k hl hh hk
    have hp : 0 < (k:ℝ)^p := pow_pos (by exact_mod_cast (by omega : 0<k)) _
    exact ⟨((lt_div_iff₀ hp).mp hl).le, ((div_lt_iff₀ hp).mp hh).le⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  let M := max (c+1) (∑ i ∈ Finset.range N, u i)
  have hM : 0 ≤ M := (show 0 ≤ c+1 by linarith).trans (le_max_left ..)
  have hAll (k : ℕ) : u k ≤ M*(k+1:ℝ)^p := by
    by_cases hk : N ≤ k
    · exact (hN k hk).2.trans (mul_le_mul (le_max_left ..)
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) hM)
    · have hsmall := Finset.single_le_sum (f := u) (fun i _ => hu i)
          (Finset.mem_range.mpr (lt_of_not_ge hk))
      exact (hsmall.trans (le_max_right ..)).trans
        (le_mul_of_one_le_right hM (one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) k; linarith)))
  constructor
  · apply IsBigO.of_bound M
    filter_upwards with t
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun i _ => hu i)),
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      ∑ i ∈ Finset.range t, u i ≤ ∑ _i ∈ Finset.range t, M*(t:ℝ)^p := by
        gcongr with i hi
        exact (hAll i).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Finset.mem_range.mp hi) _) hM)
      _ = _ := by simp [pow_succ]; ring
  · apply IsBigO.of_bound ((3:ℝ)^(p+1)/(c/2))
    filter_upwards [eventually_ge_atTop (2*N+2)] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun i _ => hu i))]
    let m := t / 2
    have hm : N ≤ m := by dsimp [m]; omega
    have hm' : t ≤ 3*m := by dsimp [m]; omega
    have hm'' : t ≤ 3*(t-m) := by dsimp [m]; omega
    have hmT : m ≤ t := by dsimp [m]; omega
    have h₁ : (t:ℝ)/3 ≤ (m:ℝ) := by
      have : (t:ℝ) ≤ 3*m := by exact_mod_cast hm'
      linarith
    have h₂ : (t:ℝ)/3 ≤ ((t-m:ℕ):ℝ) := by
      have : (t:ℝ) ≤ 3*((t-m:ℕ):ℝ) := by exact_mod_cast hm''
      linarith
    have hlo : ((t:ℝ)/3)*(c/2*((t:ℝ)/3)^p) ≤ ∑ i ∈ Finset.range t, u i := by
      calc
        _ ≤ ((t-m:ℕ):ℝ)*(c/2*(m:ℝ)^p) := by gcongr
        _ = ∑ _i ∈ Finset.Ico m t, (c/2*(m:ℝ)^p) := by simp
        _ ≤ ∑ i ∈ Finset.Ico m t, u i := by
          apply Finset.sum_le_sum
          intro i hi
          have hmi := (Finset.mem_Ico.mp hi).1
          exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (by exact_mod_cast hmi) _) (by linarith)).trans (hN i (hm.trans hmi)).1
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) (fun i _ _ => hu i)
    have hc' : 0 < c/2 := by linarith
    calc
      (t:ℝ)^(p+1) = ((3:ℝ)^(p+1)/(c/2))*(((t:ℝ)/3)*(c/2*((t:ℝ)/3)^p)) := by
        rw [div_pow, pow_succ, pow_succ]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)

/-- Normalized binomial coefficients pick out the highest nilpotent power. -/
theorem choose_scaled (j d : ℕ) (hj : j ≤ d) :
    Tendsto (fun k : ℕ => (k.choose j : ℝ) / (k : ℝ)^d) atTop
      (𝓝 (if j=d then (j.factorial:ℝ)⁻¹ else 0)) := by
  have he := (isEquivalent_choose j).div
    (IsEquivalent.refl (u := fun k : ℕ => (k : ℝ)^d) (l := atTop))
  apply he.symm.tendsto_nhds
  rcases eq_or_lt_of_le hj with rfl | hlt
  · simp only [if_pos rfl]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hp : (k:ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    dsimp
    field_simp
  · rw [if_neg hlt.ne]
    have lim := (tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) hlt).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa [Pi.div_def, Function.comp_def, div_div, mul_comm] using lim.div_const (j.factorial:ℝ)

section Block
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Mat (ι : Type*) := Matrix ι ι ℂ

def covariance (J Q : Mat ι) (t : ℕ) : Mat ι :=
  ∑ k ∈ Finset.range t, J^k * Q * star (J^k)

theorem covariance_step (J Q : Mat ι) (t : ℕ) :
    covariance J Q (t+1) = J * covariance J Q t * star J + Q := by
  rw [covariance, Finset.sum_range_succ', covariance, Finset.mul_sum, Finset.sum_mul]
  simp [pow_succ', mul_assoc]

/-- A finite-dimensional nilpotent perturbation of the identity. -/
theorem unipotent_power (N : Mat ι) (d k : ℕ) (hnil : N^(d+1)=0) :
    (1+N)^k = ∑ j ∈ Finset.range (d+1), (k.choose j : ℝ) • N^j := by
  rw [add_comm, (Commute.one_right N).add_pow]
  have hterm (j : ℕ) : N^j * (1 : Mat ι)^(k-j) * (k.choose j : Mat ι) =
      (k.choose j : ℝ) • N^j := by simp [Nat.cast_smul_eq_nsmul, Nat.cast_comm]
  simp_rw [hterm]
  rcases le_total k d with h | h
  · apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    have : k < j := by simp at hj; omega
    simp [Nat.choose_eq_zero_of_lt this]
  · symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro j _ hj
    have : d+1 ≤ j := by simpa using hj
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le this
    simp [pow_add, hnil]

theorem scaled_unipotent_power (N : Mat ι) (d : ℕ) (hnil : N^(d+1)=0) :
    Tendsto (fun k : ℕ => ((k:ℝ)^d)⁻¹ • (1+N)^k) atTop
      (𝓝 (((d.factorial:ℝ)⁻¹) • N^d)) := by
  have hsum := tendsto_finsetSum (Finset.range (d+1)) (f := fun (j k : ℕ) =>
    ((k.choose j:ℝ)/(k:ℝ)^d) • N^j) (a := fun j =>
    (if j=d then (j.factorial:ℝ)⁻¹ else 0) • N^j) (fun j hj =>
      (choose_scaled j d (by simpa using Finset.mem_range.mp hj)).smul_const (N^j))
  convert hsum using 1
  · ext k : 1
    rw [unipotent_power N d k hnil, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul]
    congr 1
    ring
  · congr 1
    simp [ite_smul]

/-- Trace energy of a single independent innovation transformed by P. -/
def energy (Q P : Mat ι) : ℝ := (P * Q * star P).trace.re

theorem energy_nonneg (Q P : Mat ι) (hQ : Q.PosSemidef) : 0 ≤ energy Q P :=
  (hQ.mul_mul_conjTranspose_same P).trace_nonneg.1

theorem continuous_energy (Q : Mat ι) : Continuous (energy Q) := by
  unfold energy Matrix.trace Matrix.diag
  fun_prop

theorem energy_real_smul (Q P : Mat ι) (a : ℝ) : energy Q (a • P) = a^2 * energy Q P := by
  simp only [energy, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, Matrix.trace_smul,
    Complex.smul_re, smul_eq_mul, sq, mul_assoc]

/-- A unit scalar eigenvalue contributes only a phase to the block power. -/
theorem energy_unit_smul (Q P : Mat ι) (z : ℂ) (hz : ‖z‖=1) :
    energy Q (z • P) = energy Q P := by
  have he : z * star z = 1 := by
    change z * (starRingEnd ℂ) z = 1
    rw [Complex.mul_conj']; simp [hz]
  simp only [energy,star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,he,mul_comm (star z) z,one_smul]

theorem covariance_trace (J Q : Mat ι) (t : ℕ) :
    (covariance J Q t).trace.re = ∑ k ∈ Finset.range t, energy Q (J^k) := by
  simp [covariance, energy, Matrix.trace_sum, Complex.re_sum]

/-- A size-(d+1) critical block is written λ • (I+N); the coordinate change
N = λ⁻¹ N₀ just scales the nilpotent shift. Positive leading-direction energy
is precisely nonzero excitation of N^d. -/
theorem projected_trace_theta (N Q : Mat ι) (z : ℂ) (d : ℕ) (hz : ‖z‖=1)
    (hnil : N^(d+1)=0) (hQ : Q.PosSemidef) (he : 0 < energy Q (N^d)) :
    (fun t => (covariance (z • (1+N)) Q t).trace.re) =Θ[atTop]
      (fun t : ℕ => (t:ℝ)^(2*d+1)) := by
  have hlim := (continuous_energy Q).continuousAt.tendsto.comp (scaled_unipotent_power N d hnil)
  have hlim' : Tendsto (fun k : ℕ => energy Q ((z • (1+N))^k) / (k:ℝ)^(2*d))
      atTop (𝓝 (((d.factorial:ℝ)⁻¹)^2 * energy Q (N^d))) := by
    rw [energy_real_smul] at hlim
    apply hlim.congr
    intro k
    change energy Q (_ • _) = _
    rw [energy_real_smul, smul_pow, energy_unit_smul Q _ _ (by simp [hz]), Nat.mul_comm 2 d,
      pow_mul, inv_pow, div_eq_inv_mul]
  simpa only [covariance_trace] using partial_sum_theta (fun k => energy Q ((z • (1+N))^k))
    (2*d) (mul_pos (by positivity) he) (fun k => energy_nonneg Q _ hQ) hlim'

end Block

section Examples

def drift2 : Mat (Fin 2) := !![1,1;0,1]
def noise2 (a b : ℂ) : Mat (Fin 2) := !![a,0;0,b]

theorem drift2_power (k : ℕ) : drift2^k = !![1,(k:ℂ);0,1] := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  | succ k ih =>
    rw [pow_succ,ih]; ext i j
    fin_cases i <;> fin_cases j <;> simp [drift2, Matrix.mul_apply, Fin.sum_univ_two,add_comm]

theorem first_variance (a b : ℂ) (t : ℕ) :
    (covariance drift2 (noise2 a b) t) 0 0 = ∑ k ∈ Finset.range t, (a + b * (k:ℂ)^2) := by
  simp only [covariance, Matrix.sum_apply, drift2_power, Matrix.star_eq_conjTranspose,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, noise2]
  apply Finset.sum_congr rfl
  intro k _
  simp
  ring

theorem size_two_cubic (t : ℕ) :
    (covariance drift2 (noise2 0 1) t) 0 0 = (t:ℂ)*(t-1)*(2*t-1)/6 := by
  rw [first_variance]; simp only [one_mul,zero_add]
  induction t with
  | zero => norm_num
  | succ t ih => rw [Finset.sum_range_succ,ih,Nat.cast_succ]; ring

theorem size_two_linear (t : ℕ) : covariance drift2 (noise2 1 0) t = (t:ℂ) • noise2 1 0 := by
  have he (k : ℕ) : drift2^k * noise2 1 0 * star (drift2^k) = noise2 1 0 := by
    rw [drift2_power]; ext i j
    fin_cases i <;> fin_cases j <;> simp [noise2, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Fin.sum_univ_two]
  simp only [covariance,he,Finset.sum_const,Finset.card_range,Nat.cast_smul_eq_nsmul]

end Examples

end CoRe.Jordan
