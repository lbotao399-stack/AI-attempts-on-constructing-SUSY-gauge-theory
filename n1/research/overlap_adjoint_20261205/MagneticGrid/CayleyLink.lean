import CoverSeam
import SphereChord

/-!
# A literal SU(2) edge for the charged perturbation

For the first direction use the Cayley transform at half a step.
The diagonal directions use the original diagonal rotation. Both
are exactly equivariant under the magnetic transition functions.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947 XuGap.NativePSU2947

def cayleyMat (z : ℂ) : Mat :=
  let b : ℂ := (Complex.normSq z:ℂ)
  (1+b)⁻¹ • !![1-b,2*z;-2*conj z,1-b]

theorem cayley_paired (z : ℂ) : paired (cayleyMat z) := by
  simp [paired,cayleyMat,map_ofNat]

theorem cayley_det (z : ℂ) : (cayleyMat z).det = 1 := by
  have p : (1:ℂ) + (Complex.normSq z:ℂ) ≠ 0 := by
    exact_mod_cast (show (1:ℝ)+Complex.normSq z ≠ 0 by
      have := Complex.normSq_nonneg z
      positivity)
  have h := Complex.mul_conj z
  simp [Matrix.det_fin_two,cayleyMat]
  field_simp
  linear_combination 4 * h

theorem cayley_star (z : ℂ) : (cayleyMat z)ᴴ = adjugate (cayleyMat z) := by
  rw [Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply,cayleyMat]

def cayley (z : ℂ) : U :=
  ⟨cayleyMat z,(cayleyMat z)ᴴ,
    by rw [cayley_star,mul_adjugate,cayley_det,one_smul],
    by rw [cayley_star,adjugate_mul,cayley_det,one_smul]⟩

theorem cayley_SU (z : ℂ) : SU (cayley z) :=
  ⟨(cayley z).inv_val,cayley_det z⟩

theorem cayley_zero : cayley 0 = 1 := by
  apply Units.ext
  change cayleyMat 0 = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cayleyMat,Matrix.one_apply]

def phaseTwice (t : ℝ) := Complex.exp (2*Complex.I*(t:ℂ))

theorem phaseTwice_unit (t : ℝ) : Complex.normSq (phaseTwice t) = 1 := by
  rw [Complex.normSq_eq_norm_sq,phaseTwice,Complex.norm_exp]
  simp

theorem diagonal_opposite (t : ℝ) : (diagonalU t)⁻¹ = diagonalU (-t) := by
  apply inv_eq_of_mul_eq_one_right
  rw [←diagonalU_add,add_neg_cancel,diagonalU_zero]

theorem cayley_phase (t : ℝ) (z : ℂ) :
    cayley (phaseTwice t * z) = diagonalU t * cayley z * (diagonalU t)⁻¹ := by
  rw [diagonal_opposite]
  apply Units.ext
  change cayleyMat (phaseTwice t * z) =
    diagonalRotation t * cayleyMat z * diagonalRotation (-t)
  have h : conj (phaseTwice t) = Complex.exp (-(2*Complex.I*(t:ℂ))) := by
    simp [phaseTwice,←Complex.exp_conj,map_ofNat]
  have a : Complex.exp (2*Complex.I*(t:ℂ)) =
      Complex.exp (Complex.I*(t:ℂ))*Complex.exp (Complex.I*(t:ℂ)) := by
    rw [←Complex.exp_add]; congr 1; ring
  have b : Complex.exp (-(2*Complex.I*(t:ℂ))) =
      Complex.exp (-(Complex.I*(t:ℂ)))*Complex.exp (-(Complex.I*(t:ℂ))) := by
    rw [←Complex.exp_add]; congr 1; ring
  have p : (1:ℂ) + (Complex.normSq z:ℂ) ≠ 0 := by
    exact_mod_cast (show (1:ℝ)+Complex.normSq z ≠ 0 by
      have := Complex.normSq_nonneg z
      positivity)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cayleyMat,diagonalRotation,Matrix.mul_diagonal,Matrix.diagonal_mul,
      phaseTwice_unit,h]
  all_goals simp only [phaseTwice,a,b,Complex.exp_neg]
  all_goals field_simp
  all_goals ring_nf
  all_goals simp

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.cayley_paired
#print axioms XuGap.MagneticGrid.cayley_det
#print axioms XuGap.MagneticGrid.cayley_star
#print axioms XuGap.MagneticGrid.cayley_SU
#print axioms XuGap.MagneticGrid.cayley_zero
#print axioms XuGap.MagneticGrid.phaseTwice_unit
#print axioms XuGap.MagneticGrid.diagonal_opposite
#print axioms XuGap.MagneticGrid.cayley_phase
