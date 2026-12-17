import CoRe.Joint
import Mathlib.Analysis.Matrix.Spectrum

noncomputable section
open scoped RealInnerProductSpace
namespace CoRe.ComplexRMS
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Complexification means applying the real-to-complex embedding to every matrix entry. -/
def complexify (M : Matrix ι ι ℝ) : Matrix ι ι ℂ := M.map Complex.ofReal

theorem real_spectrum_complexify (M : Matrix ι ι ℝ) :
    spectrum ℝ (complexify M) = spectrum ℝ M := by
  ext r
  rw [spectrum.mem_iff,spectrum.mem_iff,Matrix.isUnit_iff_isUnit_det,Matrix.isUnit_iff_isUnit_det]
  have h : algebraMap ℝ (Matrix ι ι ℂ) r - complexify M =
      (algebraMap ℝ (Matrix ι ι ℝ) r - M).map Complex.ofReal := by
    ext i j
    by_cases h : i = j <;> simp [complexify,Matrix.algebraMap_eq_diagonal,Matrix.diagonal,h]
  rw [h]
  have hd := Complex.ofRealHom.map_det (algebraMap ℝ (Matrix ι ι ℝ) r - M)
  change (((algebraMap ℝ (Matrix ι ι ℝ) r - M).det : ℝ) : ℂ) = ((algebraMap ℝ (Matrix ι ι ℝ) r - M).map Complex.ofReal).det at hd
  rw [← hd]
  simp

theorem hermitian_complexify (M : Matrix ι ι ℝ) (h : M.IsHermitian) :
    (complexify M).IsHermitian := by
  exact h.map Complex.ofReal (by intro z; simp)

theorem complex_spectrum (M : Matrix ι ι ℝ) (h : M.IsHermitian) :
    spectrum ℂ (complexify M) = Complex.ofReal '' spectrum ℝ M := by
  rw [(hermitian_complexify M h).spectrum_eq_image_range,
    ← (hermitian_complexify M h).spectrum_real_eq_range_eigenvalues,real_spectrum_complexify]
  rfl

theorem radius_transport (M : Matrix ι ι ℝ) (h : M.IsHermitian) :
    spectralRadius ℂ (complexify M) = spectralRadius ℝ M := by
  unfold spectralRadius
  apply le_antisymm
  · refine iSup₂_le fun z hz => ?_
    rw [complex_spectrum M h] at hz
    obtain ⟨r,hr,rfl⟩ := hz
    simpa using (le_iSup₂ (f := fun r (_ : r ∈ spectrum ℝ M) => (‖r‖₊:ENNReal)) r hr)
  · refine iSup₂_le fun r hr => ?_
    have hm : (r:ℂ) ∈ spectrum ℂ (complexify M) := by
      rw [complex_spectrum M h]
      exact ⟨r,hr,rfl⟩
    simpa using (le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ (complexify M)) => (‖z‖₊:ENNReal)) (r:ℂ) hm)

/-- Entries of the actual RMS derivative in the Euclidean coordinate basis. -/
theorem rms_entries (d ε : ℝ) (z : EuclideanSpace ℝ ι) (i j : ι) :
    Joint.coordinates (Differential.rmsJac d ε z) i j =
      (Real.sqrt (‖z‖^2/d+ε))⁻¹ * (if i=j then 1 else 0) -
      ((Real.sqrt (‖z‖^2/d+ε))⁻¹ / (d*(‖z‖^2/d+ε))) * z j * z i := by
  have h := Joint.coordinates_apply (Differential.rmsJac d ε z) (EuclideanSpace.single j 1) i
  symm
  simpa [Differential.rmsJac,Matrix.mulVec,dotProduct,Pi.single_apply,
    EuclideanSpace.inner_single_right,PiLp.smul_apply,mul_assoc] using h

/-- Symmetry is proved for the RMS derivative, not supplied as a spectral assumption. -/
theorem rms_hermitian (d ε : ℝ) (z : EuclideanSpace ℝ ι) :
    (Joint.coordinates (Differential.rmsJac d ε z)).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [star_trivial,rms_entries]
  by_cases h : i = j
  · subst j; rfl
  · simp only [h,Ne.symm h,if_false,mul_zero]
    ring

/-- Spectrum transport from continuous operators to their actual coordinate matrix. -/
theorem coordinate_spectrum (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    spectrum ℝ (Joint.coordinates T) = spectrum ℝ T := by
  rw [ContinuousLinearMap.spectrum_eq]
  exact AlgEquiv.spectrum_eq (Matrix.toLpLinAlgEquiv (R := ℝ) (n := ι) 2).symm T.toLinearMap

theorem coordinate_radius (T : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    spectralRadius ℝ (Joint.coordinates T) = spectralRadius ℝ T := by
  simp only [spectralRadius,coordinate_spectrum]

/-- Literal complex-matrix spectral radius of the RMS Jacobian on the fixed sphere. -/
theorem sphere_radius {d ε : ℝ} (hd : 0 < d) (he : 0 ≤ ε) (he1 : ε < 1)
    (hn : 2 ≤ Fintype.card ι) (z : EuclideanSpace ℝ ι) (hz : ‖z‖^2 = d*(1-ε)) :
    spectralRadius ℂ (complexify (Joint.coordinates (Differential.rmsJac d ε z))) = 1 := by
  rw [radius_transport _ (rms_hermitian d ε z),coordinate_radius]
  exact Differential.sphere_spectral_radius (by simpa using hn) hd he he1 z hz

/-- Literal complex-matrix spectral radius at the expanding origin. -/
theorem origin_radius [Nonempty ι] (d ε : ℝ) :
    spectralRadius ℂ (complexify (Joint.coordinates (Differential.rmsJac (E := EuclideanSpace ℝ ι) d ε 0))) =
      (‖(Real.sqrt ε)⁻¹‖₊ : ENNReal) := by
  rw [radius_transport _ (rms_hermitian d ε 0),coordinate_radius,Differential.origin_spectral_radius]

end CoRe.ComplexRMS

