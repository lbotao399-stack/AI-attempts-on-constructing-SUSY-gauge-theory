import CellKernel
import XuGap.NativeMagneticSmoothPerturb947

/-!
# All orders for the reflected edge using the weighted theta identities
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

theorem regular_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E → Mat)
    (h : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j)) : ContDiff ℝ ∞ A := by
  have q : ContDiff ℝ ∞ (fun x => fun i j => A x i j) :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => h i j
  exact entries.contDiff.comp q

theorem regular_cayley : ContDiff ℝ ∞ cayleyMat := by
  have s : ContDiff ℝ ∞ (fun z : ℂ => (Complex.normSq z:ℂ)) := by
    simp_rw [←Complex.mul_conj]
    exact contDiff_id.mul Complex.conjCLE.contDiff
  have p : ContDiff ℝ ∞ (fun z : ℂ => (1+(Complex.normSq z:ℂ))⁻¹) := by
    apply (contDiff_const.add s).inv
    intro z
    exact_mod_cast (show (1:ℝ)+Complex.normSq z ≠ 0 by
      have := Complex.normSq_nonneg z
      positivity)
  apply regular_entries
  intro i j
  fin_cases i <;> fin_cases j
  · exact p.mul (contDiff_const.sub s)
  · exact p.mul (contDiff_const.mul contDiff_id)
  · exact p.mul (contDiff_const.mul Complex.conjCLE.contDiff)
  · exact p.mul (contDiff_const.sub s)

theorem regular_diagonal : ContDiff ℝ ∞ diagonalRotation := by
  have h : ContDiff ℝ ∞ (fun t : ℝ => Complex.I * (t:ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  apply regular_entries
  intro i j
  fin_cases i <;> fin_cases j
  · exact h.cexp
  · exact contDiff_const
  · exact contDiff_const
  · exact (show ContDiff ℝ ∞ (fun t : ℝ => -Complex.I * (t:ℂ)) from
      contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

theorem regular_reflection : ContDiff ℝ ∞ reflected := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [reflected] <;> fun_prop

theorem regular_charge (ε : ℝ) (i : Fin 4) :
    ContDiff ℝ ∞ (fun p : Vec × ℝ => chargeEntry ε p.2 p.1 i) := by
  have h : ContDiff ℝ ∞ (fun p : Vec × ℝ => p.2*ε*e i 0/2) :=
    ((contDiff_snd.mul contDiff_const).mul contDiff_const).div_const _
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h)).mul
    ((contDiff_infty.mpr perturbPhi_contDiff_nat).comp (regular_reflection.comp contDiff_fst))

theorem regular_edge (ε : ℝ) (i : Fin 4) : ContDiff ℝ ∞ (matrixEdge ε i) := by
  have h : ContDiff ℝ ∞ (fun p : Vec × ℝ => p.2*edgeAngle p.1 i) := by
    unfold edgeAngle
    fun_prop
  exact (regular_cayley.comp (regular_charge ε i)).mul (regular_diagonal.comp h)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.regular_entries
#print axioms XuGap.MagneticGrid.regular_cayley
#print axioms XuGap.MagneticGrid.regular_diagonal
#print axioms XuGap.MagneticGrid.regular_reflection
#print axioms XuGap.MagneticGrid.regular_charge
#print axioms XuGap.MagneticGrid.regular_edge
