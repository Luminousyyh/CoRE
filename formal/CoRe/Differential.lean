import CoRe.Dynamics
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Basic

noncomputable section
open scoped RealInnerProductSpace
namespace CoRe.Differential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Coordinate-free form of the displayed RMS Jacobian. -/
def rmsJac (d ε : ℝ) (z : E) : E →L[ℝ] E :=
  (Real.sqrt (‖z‖^2/d+ε))⁻¹ • ContinuousLinearMap.id ℝ E -
    ((Real.sqrt (‖z‖^2/d+ε))⁻¹ / (d*(‖z‖^2/d+ε))) • (innerSL ℝ z).smulRight z

theorem rms_derivative {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) (z : E) :
    HasFDerivAt (Dynamics.rms d ε) (rmsJac d ε z) z := by
  have hq : 0 < ‖z‖^2/d+ε := by positivity
  have hs := Real.sqrt_pos.mpr hq
  have h0 : HasFDerivAt (fun y : E => ‖y‖^2/d+ε) (d⁻¹ • (2 • innerSL ℝ z)) z := by
    simpa only [div_eq_mul_inv, mul_comm] using
      ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_mul d⁻¹).add_const ε
  have h := h0.sqrt hq.ne'
  have hi := (hasDerivAt_inv hs.ne').comp_hasFDerivAt z h
  convert! hi.smul (hasFDerivAt_id z) using 1
  ext u
  simp only [rmsJac, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  simp only [smul_smul, smul_eq_mul]
  simp only [Function.comp_apply,id_eq,smul_eq_mul]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 1
  congr 1
  rw [Real.sq_sqrt hq.le]
  field_simp
  <;> ring
theorem rms_fixed_iff {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) (z : E) :
    Dynamics.rms d ε z = z ↔ z = 0 ∨ ‖z‖^2 = d*(1-ε) := by
  have hq : 0 < ‖z‖^2/d+ε := by positivity
  have hs := Real.sqrt_pos.mpr hq
  by_cases hz : z = 0
  · simp [hz,Dynamics.rms]
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  constructor
  · intro h
    right
    have hnorm := congrArg norm h
    rw [Dynamics.rms,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)] at hnorm
    have hi : (Real.sqrt (‖z‖^2/d+ε))⁻¹ = 1 := by nlinarith
    have hr : Real.sqrt (‖z‖^2/d+ε) = 1 := inv_eq_one.mp hi
    have hsq := Real.sq_sqrt hq.le
    rw [hr] at hsq
    field_simp at hsq
    nlinarith
  · rintro (h | h)
    · exact (hz h).elim
    · have hq1 : ‖z‖^2/d+ε = 1 := by rw [h]; field_simp; ring
      simp [Dynamics.rms,hq1]

theorem rmsJac_sphere {d ε : ℝ} (hd : 0 < d) (z u : E)
    (hz : ‖z‖^2 = d*(1-ε)) :
    rmsJac d ε z u = u - (⟪z,u⟫/d) • z := by
  have hq : ‖z‖^2/d+ε = 1 := by rw [hz]; field_simp; ring
  simp only [rmsJac,hq,Real.sqrt_one,inv_one,mul_one,one_smul]
  simp [smul_smul,div_eq_mul_inv,mul_comm]

theorem sphere_radial {d ε : ℝ} (hd : 0 < d) (z : E)
    (hz : ‖z‖^2 = d*(1-ε)) : rmsJac d ε z z = ε • z := by
  rw [rmsJac_sphere hd z z hz,real_inner_self_eq_norm_sq,hz]
  have h : d*(1-ε)/d = 1-ε := mul_div_cancel_left₀ _ hd.ne'
  rw [h]
  module

theorem sphere_tangent {d ε : ℝ} (hd : 0 < d) (z u : E)
    (hz : ‖z‖^2 = d*(1-ε)) (hu : ⟪z,u⟫ = 0) : rmsJac d ε z u = u := by
  simp [rmsJac_sphere hd z u hz,hu]

theorem origin_derivative (d ε : ℝ) :
    rmsJac (E := E) d ε 0 = (Real.sqrt ε)⁻¹ • ContinuousLinearMap.id ℝ E := by
  simp [rmsJac]

theorem origin_expansion {ε : ℝ} (he : 0 < ε) (he1 : ε < 1) :
    1 < (Real.sqrt ε)⁻¹ := by
  exact one_lt_inv₀ (Real.sqrt_pos.mpr he) |>.mpr (by simpa using Real.sqrt_lt_sqrt he.le he1)

/-- General continuous bilinear modulation includes coordinatewise noise times zW. -/
def rawInjection (m : E →L[ℝ] E →L[ℝ] E) (W : E →L[ℝ] E) (p : E × E) : E :=
  p.1 + m p.2 (W p.1)

def rawJac (m : E →L[ℝ] E →L[ℝ] E) (W : E →L[ℝ] E) (z ξ : E) : E × E →L[ℝ] E :=
  (ContinuousLinearMap.id ℝ E + (m ξ).comp W).coprod (m.flip (W z))

theorem raw_derivative (m : E →L[ℝ] E →L[ℝ] E) (W : E →L[ℝ] E) (p : E × E) :
    HasFDerivAt (rawInjection m W) (rawJac m W p.1 p.2) p := by
  have hf := (ContinuousLinearMap.fst ℝ E E).hasFDerivAt (x := p)
  have hs := (ContinuousLinearMap.snd ℝ E E).hasFDerivAt (x := p)
  have h := hf.add ((m.hasFDerivAt.comp p hs).clm_apply (W.hasFDerivAt.comp p hf))
  convert! h using 1
  ext u <;> simp [rawJac,add_comm,add_left_comm]

theorem injection_derivative {d ε : ℝ} (hd : 0 < d) (he : 0 < ε)
    (m : E →L[ℝ] E →L[ℝ] E) (W : E →L[ℝ] E) (z : E) :
    HasFDerivAt (fun p : E × E => Dynamics.rms d ε (rawInjection m W p))
      ((rmsJac d ε z).comp
        ((ContinuousLinearMap.id ℝ E).coprod (m.flip (W z)))) (z,0) := by
  have h := (rms_derivative hd he (rawInjection m W (z,0))).comp (z,0)
    (raw_derivative m W (z,0))
  convert! h using 1 <;> simp [rawInjection,rawJac,Function.comp_def]

/-- Both derivatives pass through the learned block, including noise gain. -/
theorem learned_composition {d ε : ℝ} (hd : 0 < d) (he : 0 < ε)
    (m : E →L[ℝ] E →L[ℝ] E) (W : E →L[ℝ] E) (z : E)
    (f : E → E) (J : E →L[ℝ] E) (hf : HasFDerivAt f J (Dynamics.rms d ε z)) :
    HasFDerivAt (fun p : E × E => f (Dynamics.rms d ε (rawInjection m W p)))
      (J.comp ((rmsJac d ε z).comp
        ((ContinuousLinearMap.id ℝ E).coprod (m.flip (W z))))) (z,0) := by
  have hf' : HasFDerivAt f J (Dynamics.rms d ε (rawInjection m W (z,0))) := by
    simpa [rawInjection] using hf
  convert! hf'.comp (z,0) (injection_derivative hd he m W z) using 1

/-- At zero noise all W give exactly the same deterministic map. -/
theorem skeleton (d ε : ℝ) (m : E →L[ℝ] E →L[ℝ] E) (W : E →L[ℝ] E) (z : E) :
    Dynamics.rms d ε (rawInjection m W (z,0)) = Dynamics.rms d ε z := by
  simp [rawInjection]

section Coordinates
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def hadamard : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  ∑ i, (PiLp.proj 2 (fun _ : ι => ℝ) i).smulRight
    ((PiLp.proj 2 (fun _ : ι => ℝ) i).smulRight (EuclideanSpace.single i 1))

@[simp] theorem hadamard_apply (x y : EuclideanSpace ℝ ι) (i : ι) :
    hadamard x y i = x i*y i := by
  simp [hadamard,ContinuousLinearMap.sum_apply,Finset.sum_apply,PiLp.proj_apply,
    PiLp.smul_apply,Pi.single_apply]

theorem raw_coordinate (W : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (z ξ : EuclideanSpace ℝ ι) (i : ι) :
    rawInjection hadamard W (z,ξ) i = z i+ξ i*(W z) i := by
  simp [rawInjection]

end Coordinates

theorem tangent_dimension [FiniteDimensional ℝ E] {z : E} (hz : z ≠ 0) :
    Module.finrank ℝ (ℝ ∙ z)ᗮ = Module.finrank ℝ E - 1 := by
  have h := (ℝ ∙ z).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hz] at h
  omega

theorem sphere_eigenspace {d ε : ℝ} (hd : 0 < d) (he1 : ε < 1) (z : E)
    (hz : ‖z‖^2 = d*(1-ε)) :
    Module.End.eigenspace (rmsJac d ε z).toLinearMap 1 = (ℝ ∙ z)ᗮ := by
  have nz : z ≠ 0 := by intro h; rw [h,norm_zero,zero_pow (by decide)] at hz; nlinarith
  ext u
  rw [Module.End.mem_eigenspace_iff,Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp only [ContinuousLinearMap.coe_coe,one_smul]
  rw [rmsJac_sphere hd z u hz,sub_eq_self,smul_eq_zero]
  simp [nz,hd.ne']

theorem sphere_norm_le {d ε : ℝ} (hd : 0 < d) (he : 0 ≤ ε) (he1 : ε ≤ 1)
    (z : E) (hz : ‖z‖^2 = d*(1-ε)) (u : E) : ‖rmsJac d ε z u‖ ≤ ‖u‖ := by
  rw [rmsJac_sphere hd z u hz]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real,inner_smul_right,real_inner_comm z u,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,hz]
  have h : ‖u‖^2-2*(⟪z,u⟫/d*⟪z,u⟫)+(⟪z,u⟫/d)^2*(d*(1-ε)) =
      ‖u‖^2-(1+ε)*⟪z,u⟫^2/d := by field_simp; ring
  rw [h]
  exact sub_le_self _ (by positivity)

theorem sphere_spectral_radius [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) {d ε : ℝ} (hd : 0 < d) (he : 0 ≤ ε) (he1 : ε < 1)
    (z : E) (hz : ‖z‖^2 = d*(1-ε)) : spectralRadius ℝ (rmsJac d ε z) = 1 := by
  have nz : z ≠ 0 := by intro h; rw [h,norm_zero,zero_pow (by decide)] at hz; nlinarith
  have dim := tangent_dimension nz
  obtain ⟨u,hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (show 0 < Module.finrank ℝ (ℝ ∙ z)ᗮ by omega)
  have hu0 : (u:E) ≠ 0 := by intro h; apply hu; exact Subtype.ext h
  have ev : Module.End.HasEigenvector (rmsJac d ε z).toLinearMap 1 (u:E) := by
    refine ⟨?_,hu0⟩
    change (u:E) ∈ Module.End.eigenspace (rmsJac d ε z).toLinearMap 1
    rw [sphere_eigenspace hd he1 z hz]
    exact u.property
  have mem : (1:ℝ) ∈ spectrum ℝ (rmsJac d ε z) := by
    rw [ContinuousLinearMap.spectrum_eq]
    exact (Module.End.hasEigenvalue_of_hasEigenvector ev).mem_spectrum
  have low : (1:ENNReal) ≤ spectralRadius ℝ (rmsJac d ε z) := by
    simpa only [spectralRadius,nnnorm_one,ENNReal.coe_one] using (le_iSup₂ (f := fun r (_ : r ∈ spectrum ℝ (rmsJac d ε z)) => (‖r‖₊:ENNReal)) (1:ℝ) mem)
  have hn : ‖rmsJac d ε z‖ ≤ 1 := (rmsJac d ε z).opNorm_le_bound (by norm_num)
    (fun u => by simpa using sphere_norm_le hd he he1.le z hz u)
  haveI : Nontrivial E := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ E)
  apply le_antisymm _ low
  exact (spectrum.spectralRadius_le_nnnorm _).trans (by exact_mod_cast hn)

/-- Exact spectral radius at the origin; a nonzero state space is essential. -/
theorem origin_spectral_radius [Nontrivial E] (d ε : ℝ) :
    spectralRadius ℝ (rmsJac (E := E) d ε 0) =
      (‖(Real.sqrt ε)⁻¹‖₊ : ENNReal) := by
  rw [origin_derivative]
  change spectralRadius ℝ (algebraMap ℝ (E →L[ℝ] E) (Real.sqrt ε)⁻¹) = _
  simp [spectralRadius]

/-- Tangential multiplicity in the paper's d-dimensional Euclidean row. -/
theorem euclidean_tangent_multiplicity {n : ℕ} {ε : ℝ} (hn : 0 < n)
    (he : ε < 1) (z : EuclideanSpace ℝ (Fin n))
    (hz : ‖z‖^2 = (n:ℝ)*(1-ε)) :
    Module.finrank ℝ (Module.End.eigenspace (rmsJac (n:ℝ) ε z).toLinearMap 1) = n-1 := by
  have hd : (0:ℝ) < n := by exact_mod_cast hn
  have nz : z ≠ 0 := by intro h; rw [h,norm_zero,zero_pow (by decide)] at hz; nlinarith
  rw [sphere_eigenspace hd he z hz,tangent_dimension nz]
  simp

/-- Row-vector zW in the paper, represented as the column map W transpose. -/
def rowMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
  (Matrix.toEuclideanLin W.transpose).toContinuousLinearMap

theorem rowMatrix_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (z : EuclideanSpace ℝ ι) (i : ι) :
    rowMatrix W z i = ∑ j, z j * W j i := by
  change (∑ j, W j i * z j) = _
  simp [mul_comm]

theorem paper_raw_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) (z ξ : EuclideanSpace ℝ ι) (i : ι) :
    rawInjection hadamard (rowMatrix W) (z,ξ) i =
      z i + ξ i * (∑ j, z j * W j i) := by
  rw [raw_coordinate,rowMatrix_apply]

/-- The noise derivative is exactly the displayed diagonal multiplier. -/
theorem hadamard_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : EuclideanSpace ℝ ι) :
    hadamard.flip z = (Matrix.toEuclideanLin (Matrix.diagonal (fun i => z i))).toContinuousLinearMap := by
  ext ξ i
  simp [hadamard_apply,Matrix.toLpLin_apply,Matrix.mulVec,dotProduct,Matrix.diagonal,mul_comm]
/-- The paper's row injection with its actual diagonal noise Jacobian. -/
theorem paper_injection_derivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) (W : Matrix ι ι ℝ)
    (z : EuclideanSpace ℝ ι) :
    HasFDerivAt (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι =>
      Dynamics.rms d ε (rawInjection hadamard (rowMatrix W) p))
      ((rmsJac d ε z).comp ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).coprod
        ((Matrix.toEuclideanLin (Matrix.diagonal (fun i => rowMatrix W z i))).toContinuousLinearMap)))
      (z,0) := by
  simpa only [hadamard_diagonal] using injection_derivative hd he hadamard (rowMatrix W) z
end CoRe.Differential



