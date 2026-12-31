import ActualOldPhysicalFockExteriorCoefficientTransport432
import ActualOldSharpNativeOccupiedImproperPhase432
import ActualOldSharpNativeBareOccupiedChargeAnti432

/-! The actual native all-AP physical spin/site/color lift
from SeaTranslations is bound to the original Fock signed
coefficient action. Improper phase is R_F=−iV, not V.
Proper action needs the genuine chirality-preserving native
Symmetry and actual charge compatibility. No entire fitted
band theorem inferred. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.SeaTranslations
  XuGap.ActualU2SpinReality XuGap.ActualU2VacuumSign
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators Matrix
noncomputable section
variable {M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot M.val))]
local notation "Ext"=>ExteriorAlgebra ℂ (SignedSlot (Slot M.val)→₀ℂ)

theorem actualOldNativeProperFockJ432(g:Symmetry M.val)
    (hCh:g.basis.actOp chir=chir):
    g.basis.V*J*g.basis.Vᵀ=J:=by
  let V:=g.basis.V
  let T:=star V
  have hc:V*chir=chir*V:=by
    have h:=congrArg (fun A:Op M.val=>A*V) hCh
    change (V*chir*star V)*V=chir*V at h
    simpa [Matrix.mul_assoc,g.basis.leftU] using h
  have h:=g.compatible
  unfold PreservesCharge at h
  change Tᵀ*charge=charge*V at h
  rw [charge_eq,Matrix.mul_neg,Matrix.neg_mul,Matrix.neg_mul,neg_inj] at h
  have hj:Tᵀ*J=J*V:=by
    have he:=congrArg (fun A:Op M.val=>A*chir) h
    rw [Matrix.mul_assoc,←Matrix.mul_assoc (J*chir),Matrix.mul_assoc J chir V,
      ←hc] at he
    simpa [Matrix.mul_assoc,actual_chir_sq] using he
  have hv:V*J=J*Tᵀ:=by
    have he:=congrArg (fun A:Op M.val=>J*A*J) hj
    simp only [Matrix.mul_assoc,J_square,Matrix.mul_neg,Matrix.neg_mul,
      Matrix.mul_one,Matrix.one_mul,neg_inj] at he
    exact he.symm
  change V*J*Vᵀ=_
  rw [hv,Matrix.mul_assoc,←Matrix.transpose_mul]
  change J*(V*star V)ᵀ=_
  rw [g.basis.rightU,Matrix.transpose_one,Matrix.mul_one]

def actualOldNativeProperFockExterior432(g:Symmetry M.val):Ext→+*Ext:=
  actualOldPhysicalProperFockExterior432 g.basis.V

def actualOldNativeImproperFockExterior432(g:Symmetry M.val):Ext→+*Ext:=
  actualOldPhysicalImproperFockExterior432 (actualOldOccupiedImproperR432 g)

def actualOldNativeChargeFockExterior432:Ext→+*Ext:=
  actualOldPhysicalChargeFockExterior432 (J:Op M.val)

theorem actualOldNativeImproperFockPhysicalLift432(g:Symmetry M.val)
    (hCh:g.basis.actOp chir= -chir):
    actualOldOccupiedImproperR432 g*J*(actualOldOccupiedImproperR432 g)ᵀ=J:=
  actualOldOccupiedImproperJ432 g hCh

theorem actualOldNativeImproperFockPhysicalBand432(g:Symmetry M.val)
    (hCh:g.basis.actOp chir= -chir)(U:Config M.val):
    actualOldOccupiedImproperR432 g*actualOldBareOccupiedProjection432 U*
      star (actualOldOccupiedImproperR432 g)=1-actualOldBareOccupiedProjection432 (g.move U):=
  actualOldOccupiedImproperBandExchange432 g hCh U

end
end Step17Source.Occupied.Marked
