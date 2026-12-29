import XuGap.WardMatrix
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod

/-!
# Finite change of basis for the differentiated overlap

The coefficient of the quadratic spin operator is −Cb/2. Its
commutator transports a row before the overlap by right multiplication
with b. No matrix inverse is taken except the fixed C⁻¹ = −C.
-/

noncomputable section
open scoped Matrix BigOperators
open Finset
namespace XuGap.Measured

variable {I : Type} [Fintype I] [DecidableEq I]

def axis (i : I) : I → ℂ := Pi.single i 1

theorem coord_sum (A : Matrix I I ℂ) (g : I → ℂ) :
    (∑ e : I × I, A e.1 e.2 • (g e.2 • axis e.1)) = A *ᵥ g := by
  rw [Fintype.sum_prod_type]
  funext i
  simp only [sum_apply,Pi.smul_apply,axis,Pi.single_apply,Matrix.mulVec,dotProduct,
    smul_eq_mul,mul_ite,mul_one,mul_zero]
  simp

theorem coord_skew (A : Matrix I I ℂ) (g : I → ℂ) :
    (∑ e : I × I, A e.1 e.2 •
      (g e.2 • axis e.1 - g e.1 • axis e.2)) = (A - Aᵀ) *ᵥ g := by
  simp only [smul_sub,sum_sub_distrib,Matrix.sub_mulVec]
  rw [coord_sum,← coord_sum Aᵀ,Fintype.sum_prod_type,Fintype.sum_prod_type]
  congr 1
  rw [sum_comm]
  rfl

def halfSpin (C b : Matrix I I ℂ) : Matrix I I ℂ := (-1/2:ℂ) • (C * b)

omit [DecidableEq I] in
theorem halfSpin_diff {C b : Matrix I I ℂ} (hb : (C * b)ᵀ = -(C * b)) :
    halfSpin C b - (halfSpin C b)ᵀ = -(C * b) := by
  rw [halfSpin,Matrix.transpose_smul,hb]
  ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.neg_apply,smul_eq_mul]
  ring

theorem halfSpin_charge {C b : Matrix I I ℂ}
    (hc : Cᵀ = -C) (hi : -C * C = 1) (hb : (C * b)ᵀ = -(C * b)) :
    (halfSpin C b - (halfSpin C b)ᵀ) * C = bᵀ := by
  rw [halfSpin_diff hb,← hb,Matrix.transpose_mul,hc,Matrix.mul_assoc,hi,Matrix.mul_one]

theorem axis_pair (C : Matrix I I ℂ) (f : I → ℂ) (j : I) :
    chargePair C f (axis j) = (C *ᵥ f) j := by
  rw [chargePair,axis,Matrix.single_one_vecMul]
  rfl

theorem matrix_drift {C b : Matrix I I ℂ}
    (hc : Cᵀ = -C) (hi : -C * C = 1) (hb : (C * b)ᵀ = -(C * b)) (f : I → ℂ) :
    (∑ e : I × I, halfSpin C b e.1 e.2 •
      (chargePair C f (axis e.2) • axis e.1 - chargePair C f (axis e.1) • axis e.2))
        = f ᵥ* b := by
  simp only [axis_pair]
  rw [coord_skew,Matrix.mulVec_mulVec,halfSpin_charge hc hi hb,Matrix.mulVec_transpose]

#print axioms XuGap.Measured.axis
#print axioms XuGap.Measured.coord_sum
#print axioms XuGap.Measured.coord_skew
#print axioms XuGap.Measured.halfSpin
#print axioms XuGap.Measured.halfSpin_diff
#print axioms XuGap.Measured.halfSpin_charge
#print axioms XuGap.Measured.axis_pair
#print axioms XuGap.Measured.matrix_drift

end XuGap.Measured
