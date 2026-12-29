import RegularSymbol
import RegularMoment

/-!
# The Fourier character in the reference coordinates and the derivative in each axis
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace ContDiff FourierTransform BigOperators ComplexConjugate
open MeasureTheory Topology Filter
open XuGap.NativePTransitions947 (Vec Shift shiftVec)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2)
set_option maxHeartbeats 1450000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 5000

variable {ε : ℝ} {u f g : Vec → Fiber}
variable {p : EuclideanSpace ℝ (Fin 4)}

def flatCoordinates : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] Vec :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 4 => ℝ)

def diracWave (p : EuclideanSpace ℝ (Fin 4)) (x : Vec) : ℂ :=
  Complex.exp ((↑(-2 * Real.pi * ⟪flatCoordinates.symm x, p⟫_ℝ) * Complex.I))

theorem regular_wave (p : EuclideanSpace ℝ (Fin 4)) : ContDiff ℝ ∞ (diracWave p) :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul
    (flatCoordinates.symm.contDiff.inner ℝ contDiff_const))).mul contDiff_const).cexp

theorem regular_axis (i : Fin 4) :
    flatCoordinates.symm (e i) = EuclideanSpace.single i 1 := by
  apply PiLp.ext
  intro j
  change e i j = _
  simp [EuclideanSpace.single_apply,e,Pi.single_apply]

theorem wave_deriv (p : EuclideanSpace ℝ (Fin 4)) (x : Vec) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => diracWave p (x+t • e i))
      (diracWave p x * ((-2 * Real.pi * Complex.I) * (p i:ℂ))) 0 := by
  have c : HasDerivAt (fun t : ℝ => ⟪flatCoordinates.symm (x+t • e i),p⟫_ℝ) (p i) 0 := by
    simp only [map_add,map_smul,regular_axis,inner_add_left,real_inner_smul_left,
      EuclideanSpace.inner_single_left,map_one,one_mul]
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (p i)).const_add ⟪flatCoordinates.symm x,p⟫_ℝ
  have a := (((c.const_mul (-2 * Real.pi)).ofReal_comp).mul_const Complex.I).cexp
  unfold diracWave
  rw [zero_smul,add_zero] at a
  convert a using 1
  push_cast
  ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.regular_wave
#print axioms XuGap.MagneticGrid.regular_axis
#print axioms XuGap.MagneticGrid.wave_deriv
