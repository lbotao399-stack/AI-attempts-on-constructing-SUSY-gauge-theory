import ActualOldSharpOddPlaneRawSpinMove432
import XuGap.ActualU1WilsonFrameU01

/-! Actual original symplectic charge contact invariance on
literal native physical slots, not a Gaussian covariance.
No configuration-dependent inverse or Pfaffian ratio.
Source-only. -/
namespace XuGap
noncomputable section
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 SeaTranslations
  ActualU1WilsonFrameU01
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem actualOldChargeSpinSquare432:chargeSpin*chargeSpin=-(1:Matrix (Fin 4) (Fin 4) ℂ):=by
  rw [chargeSpin_literal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply,Fin.sum_univ_four,Matrix.one_apply]

theorem actualOldNativeChargeSquare432:charge (n:=n)*charge=-(1:Op n):=by
  unfold charge
  rw [liftSpin_mul,actualOldChargeSpinSquare432,liftSpin_neg,liftSpin_one]

def actualOldPhysicalChargeInverse432:Op n:= -charge

theorem actualOldPhysicalChargeInverseLeft432:
    actualOldPhysicalChargeInverse432 (n:=n)*charge=1:=by
  rw [actualOldPhysicalChargeInverse432,neg_mul,actualOldNativeChargeSquare432,neg_neg]

theorem actualOldPhysicalChargeInverseRight432:
    charge*actualOldPhysicalChargeInverse432 (n:=n)=1:=by
  rw [actualOldPhysicalChargeInverse432,mul_neg,actualOldNativeChargeSquare432,neg_neg]

theorem actualOldNativeChargeContactMove432(g:Symmetry n):
    star g.basis.V*actualOldPhysicalChargeInverse432*(star g.basis.V)ᵀ=
      actualOldPhysicalChargeInverse432:=by
  have h:=g.compatible
  unfold PreservesCharge at h
  let C:Op n:=charge
  let Ci:Op n:=actualOldPhysicalChargeInverse432
  change (star g.basis.V)ᵀ*C=C*g.basis.V at h
  have ht:(star g.basis.V)ᵀ=C*g.basis.V*Ci:=by
    rw [←h,Matrix.mul_assoc,actualOldPhysicalChargeInverseRight432,Matrix.mul_one]
  change star g.basis.V*Ci*(star g.basis.V)ᵀ=Ci
  rw [ht,←Matrix.mul_assoc,Matrix.mul_assoc (star g.basis.V) Ci C,
    actualOldPhysicalChargeInverseLeft432,Matrix.mul_one,g.basis.leftU,Matrix.one_mul]

/-- Original actual raw two row contact. F and U can have
different actual external labels. Same right multiplication
on both leaves the physical charge inverse contraction exact. -/
theorem actualOldNativeFineMixedContactMove432(g:Symmetry n)
    {J K:Type}[Fintype J][Fintype K]
    (F:Matrix J (Slot n) ℂ)(U:Matrix K (Slot n) ℂ):
    (F*star g.basis.V)*actualOldPhysicalChargeInverse432*(U*star g.basis.V)ᵀ=
      F*actualOldPhysicalChargeInverse432*Uᵀ:=by
  rw [Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [←Matrix.mul_assoc (star g.basis.V) actualOldPhysicalChargeInverse432,
    ←Matrix.mul_assoc,actualOldNativeChargeContactMove432]
  simp [Matrix.mul_assoc]

end
end XuGap
