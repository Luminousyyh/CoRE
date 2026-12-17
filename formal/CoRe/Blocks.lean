import CoRe.Jordan
import CoRe.Linearization

noncomputable section
open Matrix Finset Filter Asymptotics
open scoped Matrix MatrixOrder ComplexOrder Topology Kronecker

namespace CoRe.Blocks

def shift (r : ℕ) : Matrix (Fin r) (Fin r) ℂ := fun i j => if i.val + 1 = j.val then 1 else 0

theorem shift_power (r k : ℕ) (i j : Fin r) :
    (shift r ^ k) i j = if i.val+k=j.val then 1 else 0 := by
  classical
  induction k generalizing i j with
  | zero => simp [Matrix.one_apply,Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ,Matrix.mul_apply]
    simp_rw [ih]
    by_cases bound : i.val+k < r
    · let l : Fin r := ⟨i.val+k,bound⟩
      rw [Finset.sum_eq_single l]
      · simp only [l,ite_true,one_mul,shift,Nat.add_succ]
      · intro j' _ hne
        have h : i.val+k ≠ j'.val := fun eq => hne (Fin.ext eq.symm)
        simp [h]
      · simp
    · have no (l : Fin r) : i.val+k ≠ l.val := by have := l.isLt; omega
      have h : i.val+(k+1) ≠ j.val := by have := j.isLt; omega
      simp [no,h]

theorem shift_top (d : ℕ) : shift (d+1)^d = Matrix.single 0 (Fin.last d) 1 := by
  ext i j
  rw [shift_power,Matrix.single_apply]
  have hi : i.val < d+1 := i.isLt
  have hj : j.val < d+1 := j.isLt
  by_cases h : i.val+d=j.val
  · have e : i = 0 := Fin.ext (by change i.val = 0; omega)
    have f : j = Fin.last d := Fin.ext (by change j.val=d; omega)
    simp [e,f]
  · rw [if_neg h]
    split_ifs with h'
    · obtain ⟨rfl,rfl⟩ := h'
      exact False.elim (h (by simp))
    · rfl

theorem shift_nilpotent (d : ℕ) : shift (d+1) ^ (d+1) = 0 := by
  ext i j
  rw [shift_power,if_neg (by have := j.isLt; omega)]
  rfl

theorem top_energy (d : ℕ) (Q : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) :
    Jordan.energy Q (shift (d+1)^d) = (Q (Fin.last d) (Fin.last d)).re := by
  rw [shift_top]
  simp [Jordan.energy,Matrix.star_eq_conjTranspose,Matrix.trace,Matrix.diag,Matrix.single_apply]

/-- The actual Jordan block with unit-modulus eigenvalue and unit
superdiagonal. Its top-order excitation is the bottom diagonal entry of
the innovation covariance, in the block coordinates. -/
theorem critical_block (d : ℕ) (z : ℂ) (hz : ‖z‖=1)
    (Q : Matrix (Fin (d+1)) (Fin (d+1)) ℂ) (hQ : Q.PosSemidef)
    (hrr : 0 < (Q (Fin.last d) (Fin.last d)).re) :
    (fun t => (Jordan.covariance (z • 1 + shift (d+1)) Q t).trace.re) =Θ[atTop]
      (fun t : ℕ => (t:ℝ)^(2*d+1)) := by
  have nz : z ≠ 0 := by intro h; simp [h] at hz
  let N := z⁻¹ • shift (d+1)
  have e : z • (1 + N) = z • 1 + shift (d+1) := by simp [N,smul_add,smul_smul,nz]
  rw [←e]
  apply Jordan.projected_trace_theta N Q z d hz _ hQ
  · dsimp [N]
    rw [smul_pow,Jordan.energy_unit_smul,top_energy]
    · exact hrr
    · simp [hz]
  · dsimp [N]
    rw [smul_pow,shift_nilpotent,smul_zero]

/-- Two distinct exact solutions of the homogeneous Lyapunov equation;
the resulting singularity is the explicit reciprocal-eigenvalue example. -/
theorem resonant_diagonal :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2,0;0,1/2]
    ¬IsUnit (1-A ⊗ₖ A) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![2,0;0,1/2]
  let S : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;1,0]
  have eq : S = A*S*Aᵀ + 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A,S,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  have nz : S ≠ 0 := by intro h; have he := congrFun (congrFun h 0) 1; norm_num [S] at he
  change ¬ IsUnit (1-A ⊗ₖ A)
  intro h
  obtain ⟨X,hx,un⟩ := (Linearization.lyapunov_unique_iff_invertible (Q := 0) (A := A)).mpr h
  exact nz ((un _ eq).trans (un 0 (by simp)).symm)

/-- The third coordinate in the direct sum of a neutral Jordan block and
the excited scalar [2] has variance (4^t−1)/3 for any first-block covariance. -/
theorem expanding_coordinate (a b c d : ℂ) (t : ℕ) :
    let A : Matrix (Fin 3) (Fin 3) ℂ := !![1,1,0;0,1,0;0,0,2]
    let Q : Matrix (Fin 3) (Fin 3) ℂ := !![a,b,0;c,d,0;0,0,1]
    Jordan.covariance A Q t 2 2 = ((4:ℂ)^t-1)/3 := by
  let A : Matrix (Fin 3) (Fin 3) ℂ := !![1,1,0;0,1,0;0,0,2]
  let Q : Matrix (Fin 3) (Fin 3) ℂ := !![a,b,0;c,d,0;0,0,1]
  have row (k : ℕ) (j : Fin 3) : (A^k) 2 j = if j = 2 then (2:ℂ)^k else 0 := by
    induction k generalizing j with
    | zero => simp [Matrix.one_apply,eq_comm]
    | succ k ih =>
      rw [pow_succ,Matrix.mul_apply,Fin.sum_univ_three]
      simp_rw [ih]
      have h0 : (0:Fin 3) ≠ 2 := by decide
      have h1 : (1:Fin 3) ≠ 2 := by decide
      simp only [if_neg h0,if_neg h1,if_true,zero_mul,zero_add]
      have r : A 2 j = if j = 2 then 2 else 0 := by
        fin_cases j <;> rfl
      rw [r]
      split_ifs <;> simp [pow_succ]
  change Jordan.covariance A Q t 2 2 = _
  simp only [Jordan.covariance,Matrix.sum_apply]
  have term (k : ℕ) : (A^k*Q*star (A^k)) 2 2 = (4:ℂ)^k := by
    have h0 : (0:Fin 3) ≠ 2 := by decide
    have h1 : (1:Fin 3) ≠ 2 := by decide
    simp only [Matrix.mul_apply,Fin.sum_univ_three,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,row,
      if_neg h0,if_neg h1,ite_true,zero_mul,zero_add,star_zero,mul_zero,add_zero]
    change 2^k * 1 * star ((2:ℂ)^k) = 4^k
    simp only [mul_one,star_pow,star_ofNat,←mul_pow]
    norm_num
  simp_rw [term]
  exact geom_sum_eq (by norm_num : (4:ℂ) ≠ 1) t |>.trans (by norm_num)

/-- The actual upper-left covariance of a full Jordan-coordinate direct sum.
The innovation may have arbitrary cross-block terms. -/
theorem project_covariance {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (J : Matrix ι ι ℂ) (A : Matrix κ κ ℂ) (Q : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (t : ℕ) :
    (Jordan.covariance (Matrix.fromBlocks J 0 0 A) Q t).toBlocks₁₁ =
    Jordan.covariance J Q.toBlocks₁₁ t := by
  ext i j
  change (∑ k ∈ range t, (Matrix.fromBlocks J 0 0 A)^k * Q * star ((Matrix.fromBlocks J 0 0 A)^k))
    (Sum.inl i) (Sum.inl j) = _
  simp only [Jordan.covariance,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Matrix.fromBlocks_diagonal_pow,←Matrix.fromBlocks_toBlocks Q]
  simp only [Matrix.star_eq_conjTranspose,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,
    Matrix.conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,Matrix.fromBlocks_apply₁₁,
    Matrix.toBlocks_fromBlocks₁₁]

/-- Projected growth of the full joint covariance, without any stability,
spectral, or excitation restriction on the complementary drift block. -/
theorem projected_critical_block {κ : Type*} [Fintype κ] [DecidableEq κ]
    (d : ℕ) (z : ℂ) (hz : ‖z‖=1) (A : Matrix κ κ ℂ)
    (Q : Matrix (Fin (d+1) ⊕ κ) (Fin (d+1) ⊕ κ) ℂ) (hQ : Q.PosSemidef)
    (hrr : 0 < (Q (Sum.inl (Fin.last d)) (Sum.inl (Fin.last d))).re) :
    (fun t => (Jordan.covariance (Matrix.fromBlocks (z • 1 + shift (d+1)) 0 0 A) Q t).toBlocks₁₁.trace.re)
      =Θ[atTop] (fun t : ℕ => (t:ℝ)^(2*d+1)) := by
  simp only [project_covariance]
  exact critical_block d z hz Q.toBlocks₁₁ (hQ.submatrix Sum.inl) hrr

end CoRe.Blocks
