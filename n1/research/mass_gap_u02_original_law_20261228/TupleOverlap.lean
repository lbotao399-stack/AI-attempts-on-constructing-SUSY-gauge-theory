import XuGap.TuplePolar
import XuGap.TuplePlaquette
import XuGap.ActualU1PolaritySpectralU01

/-!
# The physical Dirac and Majorana matrices on the original support

Use the U01 spectral evaluation of the actual series. At the endpoints
±1/2 the continuous extension still gives the exact sign. At points
outside the support the two unweighted definitions need not agree.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualU1AdmittedPolarityU01 ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n] {β : ℝ}

theorem supported_polarity (U : Config n)
    (h : ActualFiniteSU2OverlapU01.gaugeDensity β U ≠ 0) :
    polarity (wilsonH U) = polarSign (wilsonH U) := by
  rw [actual_polarity_is_spectral_sign β U h, polarSign,
    (actual_wilson_hermitian U).cfc_eq, Matrix.IsHermitian.cfc]
  have he : (fun i => if 0 < (actual_wilson_hermitian U).eigenvalues i then (1 : ℝ) else -1) =
      plateauSign ∘ (actual_wilson_hermitian U).eigenvalues :=
    funext fun i => (plateauSign_half (actual_wilson_gap β U h i)).symm
  rw [he,spec]
  rfl

theorem tupleConfig_overlap (U : BoxGauge n) (h : XuGap.gaugeDensity β U ≠ 0) :
    overlap (tupleConfig n U) = tupleOp n (physicalOverlap U) := by
  have ht : ActualFiniteSU2OverlapU01.gaugeDensity β (tupleConfig n U) ≠ 0 := by
    rwa [tupleConfig_density]
  rw [overlap,supported_polarity _ ht,tupleConfig_polar,tupleSpin_chir,physicalOverlap,
    SpinTransport.halfOverlap,SpinTransport.polarStep,← Complex.coe_smul (1/2 : ℝ),
    map_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,map_add,map_mul,map_one]
  rfl

theorem tupleConfig_massive (U : BoxGauge n) (h : XuGap.gaugeDensity β U ≠ 0) (m : ℝ) :
    massive (tupleConfig n U) m = tupleOp n (massiveOverlap U m) := by
  rw [massive,tupleConfig_overlap U h,massiveOverlap,← Complex.coe_smul m,
    ← Complex.coe_smul (1-m),map_add,map_smul,map_smul,map_one]

theorem tupleConfig_majorana (U : BoxGauge n) (h : XuGap.gaugeDensity β U ≠ 0) (m : ℝ) :
    ActualFiniteSU2OverlapU01.majoranaMatrix (tupleConfig n U) m =
      tupleOp n (XuGap.majoranaMatrix U m) := by
  rw [ActualFiniteSU2OverlapU01.majoranaMatrix,tupleConfig_massive _ h,tupleSpin_charge,
    XuGap.majoranaMatrix,map_mul]

end XuGap

#print axioms XuGap.supported_polarity
#print axioms XuGap.tupleConfig_overlap
#print axioms XuGap.tupleConfig_massive
#print axioms XuGap.tupleConfig_majorana
