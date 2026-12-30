import Regularity.Theta
import SmoothEdge

/-!
# All-order regularity of the actual connection, lifted from SmoothEdge
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)


theorem matrix_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : E → Mat)
    (h : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j)) : ContDiff ℝ ∞ A :=
  entries.contDiff.comp (show ContDiff ℝ ∞ (fun x => fun i j => A x i j)
    from contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => h i j)

theorem cayley_smooth : ContDiff ℝ ∞ cayleyMat := by
  have s : ContDiff ℝ ∞ (fun z : ℂ => (Complex.normSq z:ℂ)) := by
    simp_rw [←Complex.mul_conj]
    exact contDiff_id.mul Complex.conjCLE.contDiff
  have p : ContDiff ℝ ∞ (fun z : ℂ => (1+(Complex.normSq z:ℂ))⁻¹) := by
    refine (contDiff_const.add s).inv fun z => ?_
    exact_mod_cast (show (1:ℝ) + Complex.normSq z ≠ 0 by
      have := Complex.normSq_nonneg z
      positivity)
  apply matrix_smooth
  intro i j
  fin_cases i <;> fin_cases j
  · exact p.mul (contDiff_const.sub s)
  · exact p.mul (contDiff_const.mul contDiff_id)
  · exact p.mul (contDiff_const.mul Complex.conjCLE.contDiff)
  · exact p.mul (contDiff_const.sub s)

theorem rotation_smooth : ContDiff ℝ ∞ diagonalRotation := by
  have h (c : ℂ) : ContDiff ℝ ∞ (fun t : ℝ => Complex.exp (c * (t:ℂ))) :=
    (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  apply matrix_smooth
  intro i j
  fin_cases i <;> fin_cases j
  · exact h _
  · exact contDiff_const
  · exact contDiff_const
  · exact h _

theorem reflection_smooth : ContDiff ℝ ∞ reflected := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [reflected] <;> fun_prop

theorem charge_smooth (ε : ℝ) (i : Fin 4) :
    ContDiff ℝ ∞ (fun p : Vec × ℝ => chargeEntry ε p.2 p.1 i) := by
  have h : ContDiff ℝ ∞ (fun p : Vec × ℝ => p.2*ε*e i 0/2) :=
    ((contDiff_snd.mul contDiff_const).mul contDiff_const).div_const _
  exact (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h)).mul
    (phi_smooth.comp (reflection_smooth.comp contDiff_fst))

theorem matrix_edge (ε : ℝ) (i : Fin 4) : ContDiff ℝ ∞ (matrixEdge ε i) := by
  have h : ContDiff ℝ ∞ (fun p : Vec × ℝ => p.2*edgeAngle p.1 i) := by
    unfold edgeAngle
    fun_prop
  exact (cayley_smooth.comp (charge_smooth ε i)).mul (rotation_smooth.comp h)

#print axioms XuGap.MagneticGrid.Regularity.matrix_smooth
#print axioms XuGap.MagneticGrid.Regularity.cayley_smooth
#print axioms XuGap.MagneticGrid.Regularity.rotation_smooth
#print axioms XuGap.MagneticGrid.Regularity.reflection_smooth
#print axioms XuGap.MagneticGrid.Regularity.charge_smooth
#print axioms XuGap.MagneticGrid.Regularity.matrix_edge

end XuGap.MagneticGrid.Regularity
