import XuGap.WardGramPencil
import XuGap.WardGramTwo

/-!
# The mass dependence of the centered row factor

At mass one every nonempty centered word vanishes. The factor
below retains that endpoint and improves the norm for positive mass.
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.WardGram
open XuGap.OriginalMeasure (charge_inverse order_mul slot_nonzero)
namespace XuGap.WardContact

variable {n : ℕ}

theorem first_square (n : ℕ) : first n * first n = -1 := by
  have h : charge (n := n) * charge = -1 := by
    have he := charge_inverse (n := n)
    rw [neg_mul] at he
    exact neg_eq_iff_eq_neg.mp he
  rw [first,← order_mul,h]
  exact map_neg (Matrix.reindexAlgEquiv ℂ ℂ (slotOrder n)) (1 : Op n) |>.trans
    (congrArg Neg.neg order_identity)

variable [NeZero n] (β : ℝ) (U : Config n) (m : ℝ)

def contactFactor := -(1 + first n * kernel U m)

theorem factor_eq : first n * contactFactor U m =
    (((1-m)/2:ℝ):ℂ) • (second U - first n) := by
  rw [contactFactor,mul_neg,mul_add,mul_one,← mul_assoc,first_square,neg_mul,one_mul,pencil]
  push_cast
  module

attribute [local instance] slot_nonzero

theorem factor_bound (hU : gaugeDensity β U ≠ 0) :
    ‖contactFactor U m‖ ≤ |1-m| := by
  rw [← unitary_mul (first n) _ (first_unit n),factor_eq,norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)).trans
  rw [XuGap.ActualU1MatrixSpectralU01.unitary_norm _ (first_unit n),
    XuGap.ActualU1MatrixSpectralU01.unitary_norm _ (second_unit β U hU)]
  linarith

#print axioms XuGap.WardContact.first_square
#print axioms XuGap.WardContact.contactFactor
#print axioms XuGap.WardContact.factor_eq
#print axioms XuGap.WardContact.factor_bound

end XuGap.WardContact
