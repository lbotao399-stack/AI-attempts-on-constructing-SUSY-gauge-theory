import RegularTransport

/-!
# Cancellation of the exact edge in the spin current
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
open Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 (Mat diagonalRotation)
open XuGap.NativeMagneticNeutralLift947 (perturbPhi)
open XuGap.NativeMagneticSmoothPerturb947 (perturbPhi_contDiff_nat)
open XuGap.ActualFiniteSU2OverlapU01 (colorBasis)

def spinFlux (i : Fin 4) (u f : Vec → Fiber) (x : Vec) :=
  ⟪diracSpin i (u x), f x⟫_ℂ

theorem spin_rotate (i : Fin 4) (A : Mat) (v : Fiber) :
    diracSpin i (rotate A v) = rotate A (diracSpin i v) := by
  apply PiLp.ext
  intro j
  rw [dirac_spin_apply]
  change (gammaSpin i).toEuclideanLin (∑ l, (realCoeff j (A * colorBasis l * star A):ℂ) • v l) =
    ∑ l, (realCoeff j (A * colorBasis l * star A):ℂ) • diracSpin i v l
  simp only [map_sum,map_smul,dirac_spin_apply]

theorem parallel_flux (ε : ℝ) (i : Fin 4) (u f : Vec → Fiber) (x : Vec) (t : ℝ) :
    ⟪diracSpin i (parallel ε u i (x,t)),parallel ε f i (x,t)⟫_ℂ =
      spinFlux i u f (x+t • e i) := by
  rw [parallel,spin_rotate,matrixEdge,rotate_actual _ (edge_SU _ _ _ _),parallel_actual,
    LinearIsometry.inner_map_map]
  rfl

theorem regular_flux (i : Fin 4) (a : ContDiff ℝ ∞ u) (b : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (spinFlux i u f) :=
  (((diracSpin i).restrictScalars ℝ).contDiff.comp a).inner ℂ b

theorem compact_flux (i : Fin 4) (u : Vec → Fiber) (b : HasCompactSupport f) :
    HasCompactSupport (spinFlux i u f) := by
  refine HasCompactSupport.of_support_subset_isCompact (K:=tsupport f) b ?_
  intro x h
  by_contra p
  apply h
  rw [spinFlux,image_eq_zero_of_nmem_tsupport p,inner_zero_right]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.spin_rotate
#print axioms XuGap.MagneticGrid.parallel_flux
#print axioms XuGap.MagneticGrid.regular_flux
#print axioms XuGap.MagneticGrid.compact_flux
