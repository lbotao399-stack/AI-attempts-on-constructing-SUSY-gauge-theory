import CellKernel
import XuGap.ActualU1WilsonFrameU01

/-!
# The physical Clifford action on a single spin-color fiber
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

open XuGap.ActualU1WilsonFrameU01 (gamma_sq gamma_star gamma_cliff)
open Matrix

def diracSpin (i : Fin 4) : Fiber →L[ℂ] Fiber :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => asSite.symm fun j => (gammaSpin i).toEuclideanLin (v j)
      map_add' := by
        intro v w
        apply PiLp.ext
        intro j
        exact map_add (gammaSpin i).toEuclideanLin (v j) (w j)
      map_smul' := by
        intro c v
        apply PiLp.ext
        intro j
        exact map_smul (gammaSpin i).toEuclideanLin c (v j) }

theorem dirac_spin_apply (i : Fin 4) (v : Fiber) (j : Fin 3) :
    diracSpin i v j = (gammaSpin i).toEuclideanLin (v j) := rfl

theorem dirac_spin_inner (i : Fin 4) (v w : Fiber) :
    ⟪diracSpin i v,w⟫_ℂ = ⟪v,diracSpin i w⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ =>
    Matrix.isHermitian_iff_isSymmetric.mp (show (gammaSpin i).IsHermitian from gamma_star i) (v j) (w j)

theorem dirac_spin_sq (i : Fin 4) (v : Fiber) : diracSpin i (diracSpin i v) = v := by
  apply PiLp.ext
  intro j
  simp only [dirac_spin_apply,Matrix.toEuclideanLin_apply,Equiv.apply_symm_apply,
    Matrix.mulVec_mulVec,gamma_sq,Matrix.one_mulVec,Equiv.symm_apply_apply]

theorem dirac_spin_anti {i j : Fin 4} (a : i ≠ j) (v : Fiber) :
    diracSpin i (diracSpin j v) = -diracSpin j (diracSpin i v) := by
  apply PiLp.ext
  intro k
  simp only [PiLp.neg_apply,dirac_spin_apply,Matrix.toEuclideanLin_apply,
    Equiv.apply_symm_apply,Matrix.mulVec_mulVec,gamma_cliff i j a,Matrix.neg_mulVec]
  rfl

theorem dirac_sum (ε : ℝ) (f : Vec → Fiber) (x : Vec) :
    continuumDirac ε f x = ∑ i, diracSpin i (covariant ε f i x) := by
  apply PiLp.ext
  intro j
  let p := PiLp.proj (𝕜:=ℂ) 2 (fun _ : Fin 3 => Spin) j
  exact (map_sum p (fun i => diracSpin i (covariant ε f i x)) Finset.univ).symm

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.dirac_spin_apply
#print axioms XuGap.MagneticGrid.dirac_spin_inner
#print axioms XuGap.MagneticGrid.dirac_spin_sq
#print axioms XuGap.MagneticGrid.dirac_spin_anti
#print axioms XuGap.MagneticGrid.dirac_sum
