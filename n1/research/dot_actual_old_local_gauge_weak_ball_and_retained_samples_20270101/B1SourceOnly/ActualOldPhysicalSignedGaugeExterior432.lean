import ActualOldFullChronologicalExteriorGaugeMove432
import ActualOldNativeResolvedWickChiral432

/-! Literal original old signed native output slot colour action.
All components transform together on the exact existing exterior
basis. It preserves physical site, spin and signed side. The row
convention agrees with LatticeGap.turn; use inverse gauge for
opposite physical covariance convention, not an arbitrary matrix. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualWickOrderedRecords851 XuGap.ActualExteriorCoefficientRead851
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
variable {m:ℕ}[NeZero m]
local notation "O" => SignedSlot (Slot m)

def actualOldSignedSlotColor432:O→Fin 3
  | .inl i=>i.2.2
  | .inr i=>i.2.2

def actualOldSignedSlotColorReplace432:O→Fin 3→O
  | .inl i,c=>.inl (i.1,i.2.1,c)
  | .inr i,c=>.inr (i.1,i.2.1,c)

def actualOldSignedSlotPhysicalShape432:O→(Site m×Fin 4)⊕(Site m×Fin 4)
  | .inl i=>.inl (i.1,i.2.1)
  | .inr i=>.inr (i.1,i.2.1)

theorem actualOldSignedSlotColorReplace_shape432(q:O)(c:Fin 3):
    actualOldSignedSlotPhysicalShape432 (actualOldSignedSlotColorReplace432 q c)=
      actualOldSignedSlotPhysicalShape432 q:=by
  cases q <;> rfl

def actualOldSignedSlotGaugeLinear432(u:SU2):(O→₀ℂ)→ₗ[ℂ](O→₀ℂ):=
  (Finsupp.basisSingleOne (R:=ℂ)(ι:=O)).constr ℂ fun q=>
    ∑c:Fin 3,(adjColor u (actualOldSignedSlotColor432 q) c:ℂ) •
      Finsupp.single (actualOldSignedSlotColorReplace432 q c) 1

theorem actualOldSignedSlotGaugeLinear_basis432(u:SU2)(q:O):
    actualOldSignedSlotGaugeLinear432 u (Finsupp.single q 1)=
      ∑c:Fin 3,(adjColor u (actualOldSignedSlotColor432 q) c:ℂ) •
        Finsupp.single (actualOldSignedSlotColorReplace432 q c) 1:=by
  unfold actualOldSignedSlotGaugeLinear432
  simpa only [Finsupp.coe_basisSingleOne] using
    (Module.Basis.constr_basis (Finsupp.basisSingleOne (R:=ℂ)(ι:=O)) ℂ
      (fun q=>∑c:Fin 3,(adjColor u (actualOldSignedSlotColor432 q) c:ℂ) •
        Finsupp.single (actualOldSignedSlotColorReplace432 q c) 1) q)

def actualOldSignedSlotGaugeExterior432(u:SU2):
    ExteriorAlgebra ℂ (O→₀ℂ)→ₐ[ℂ]ExteriorAlgebra ℂ (O→₀ℂ):=
  actualOldExteriorSlotAction432 (actualOldSignedSlotGaugeLinear432 u)

/-- Actual complete wedge action on an individual generator;
a numerical exterior coefficient is read only after a complete
colour tensor sum. This is not termwise fixed coefficient. -/
theorem actualOldSignedSlotGaugeExterior_ι432(u:SU2)(q:O):
    actualOldSignedSlotGaugeExterior432 u (ExteriorAlgebra.ι ℂ (Finsupp.single q 1))=
      ∑c:Fin 3,(adjColor u (actualOldSignedSlotColor432 q) c:ℂ) •
        ExteriorAlgebra.ι ℂ (Finsupp.single (actualOldSignedSlotColorReplace432 q c) 1):=by
  unfold actualOldSignedSlotGaugeExterior432 actualOldExteriorSlotAction432
  rw [ExteriorAlgebra.map_apply_ι,actualOldSignedSlotGaugeLinear_basis432]
  simp only [map_sum,map_smul]

end Step17Source.Occupied.Marked
