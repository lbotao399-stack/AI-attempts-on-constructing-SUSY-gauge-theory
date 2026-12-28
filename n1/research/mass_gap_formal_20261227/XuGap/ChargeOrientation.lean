import XuGap.PfaffianOrder

/-!
# Normalization of one Majorana charge

The sign per site is minus one for the three adjoint colours.
No orientation depending on the gauge field or on a spectral
decomposition is used.
-/

noncomputable section
open Matrix
open scoped Kronecker
namespace XuGap

variable {n : ℕ} [NeZero n]

def chargeSign (p : MajoranaPairs n) : ℂ := if p.1.2 = 0 then -1 else 1

theorem chargeForm_pairOrder (n : ℕ) [NeZero n] :
    (chargeForm n).submatrix (pairOrder n) (pairOrder n) =
      pairedCharge (chargeSign (n := n)) := by
  rw [chargeForm, spinReal, spinGrade, liftSpin_mul, boxJ, boxChir, ← mul_kronecker_mul,
    one_mul, mul_one, liftSpin]
  ext ⟨⟨⟨x,h⟩,c⟩,i⟩ ⟨⟨⟨y,k⟩,d⟩,j⟩
  simp only [submatrix_apply, pairOrder, Equiv.coe_fn_mk, neg_apply, kronecker_apply,
    Matrix.one_apply, Prod.mk.injEq, pairedCharge, of_apply, chargeSign]
  by_cases he : x = y <;> by_cases hc : c = d <;>
    fin_cases h <;> fin_cases k <;> simp [he,hc,sigmaZ]

theorem orientedPf_chargeForm (n : ℕ) [NeZero n] :
    orientedPf (chargeForm n) = (-1) ^ (n ^ 4) := by
  rw [orientedPf_pairOrder, chargeForm_pairOrder, orderedPf_pairedCharge]
  simp only [MajoranaPairs, Fintype.prod_prod_type, Fin.prod_univ_two,
    Fin.prod_univ_three, chargeSign]
  simp [boxSite_count]

theorem orientedPf_charge_even (hn : Even n) : orientedPf (chargeForm n) = 1 := by
  rw [orientedPf_chargeForm, (hn.pow_of_ne_zero (by decide : 4 ≠ 0)).neg_one_pow]

end XuGap

#print axioms XuGap.chargeForm_pairOrder
#print axioms XuGap.orientedPf_chargeForm
#print axioms XuGap.orientedPf_charge_even
