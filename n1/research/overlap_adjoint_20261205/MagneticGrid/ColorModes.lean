import ColorColumn

/-!
# Actual diagonal adjoint eigenvectors with the color trace metric
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Set Matrix
open scoped Matrix.L2OpNorm
open XuGap.NativePTransitions947 XuGap.NativePSU2947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.ActualFiniteSU2OverlapU01 (Site Config SU2 coord advance fundamental colorBasis)
open XuGap.ActualU1AdjointAlgebraU01
open XuGap.MagneticSpin947 (Spin)
open scoped ComplexConjugate
open XuGap.MagneticMixedDerivatives947 (magneticC cov pD)
open XuGap.MagneticPhysicalSeam947 (phase)
open XuGap.MagneticNegativeFlux947 (negativeC negativePhase)

def upper : Fin 3 → ℂ := colorRead 1 0 0
def lowerColor : Fin 3 → ℂ := colorRead 0 1 0
def neutral : Fin 3 → ℂ := Pi.single 2 1

theorem diagonal_color (t : ℝ) (p q z : ℂ) :
    diagonalRotation t * !![z,p;q,-z] * diagonalRotation (-t) =
      !![z, phaseTwice t * p; conj (phaseTwice t) * q,-z] := by
  have h : conj (phaseTwice t) = Complex.exp (-(2*Complex.I*(t:ℂ))) := by
    simp [phaseTwice,←Complex.exp_conj,map_ofNat]
  have a : Complex.exp (2*Complex.I*(t:ℂ)) =
      Complex.exp (Complex.I*(t:ℂ))*Complex.exp (Complex.I*(t:ℂ)) := by
    rw [←Complex.exp_add]; congr 1; ring
  have b : Complex.exp (-(2*Complex.I*(t:ℂ))) =
      Complex.exp (-(Complex.I*(t:ℂ)))*Complex.exp (-(Complex.I*(t:ℂ))) := by
    rw [←Complex.exp_add]; congr 1; ring
  rw [h,phaseTwice,a,b]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagonalRotation,Matrix.diagonal_mul,Matrix.mul_diagonal,Complex.exp_neg]
  all_goals try field_simp
  all_goals ring

def onLine (a : Fin 3 → ℂ) (χ : ℝ → ℂ) : Prop :=
  ∀ t v, fiberAct (diagonalRead t) (tint a v) = tint a (χ t • v)

theorem upper_line : onLine upper phaseTwice := by
  intro t v
  apply tint_action
  rw [upper,basisMat,color_basis,mul_smul_comm,smul_mul_assoc,diagonal_color]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  ring

theorem lower_line : onLine lowerColor (fun t => conj (phaseTwice t)) := by
  intro t v
  apply tint_action
  rw [lowerColor,basisMat,color_basis,mul_smul_comm,smul_mul_assoc,diagonal_color]
  ext i j
  fin_cases i <;> fin_cases j <;> simp
  ring

theorem neutral_line : onLine neutral (fun _ => 1) := by
  intro t v
  apply tint_action
  have a : basisMat neutral = !![Complex.I,0;0,-Complex.I] := by
    simp [basisMat,neutral,Pi.single_apply]
  rw [a,diagonal_color]
  simp

theorem neutral_inner (p q z : ℂ) :
    (∑ j, star (colorRead p q z j)*neutral j) = star ((Real.sqrt 2:ℂ)*z) := by
  simp [neutral,Pi.single_apply,colorRead]

theorem neutral_unit : (∑ j, star (neutral j)*neutral j) = 1 := by
  simp [neutral,Pi.single_apply]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.diagonal_color
#print axioms XuGap.MagneticGrid.upper_line
#print axioms XuGap.MagneticGrid.lower_line
#print axioms XuGap.MagneticGrid.neutral_line
#print axioms XuGap.MagneticGrid.neutral_inner
#print axioms XuGap.MagneticGrid.neutral_unit
