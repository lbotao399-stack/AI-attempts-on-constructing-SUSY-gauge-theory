import ActualOldInheritedChosenBasisProvenance432
import ActualExplicitProvenanceChainFiberJan02

/-! Bridge the strict finite disjoint-chain/fiber theorem to
the LITERAL original old inherited basis provenance recurrence.
Marks use its exact external split legality, not a nonzero
selection test. The strict recurrence leaf was independently
replayed on Lean4.32; this full native bridge is source-only
pending original imports. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
open OriginalActualThreeListArgumentMatrices948
open ActualExplicitProvenanceChainFiberJan02
variable {N:ℕ+}{Mark:Type}[Fintype Mark][LinearOrder Mark]
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "BasisN"=>Finset (SignedSlot (Slot N.val))
local notation "Ext"=>OldInheritedExt432 N.val

theorem actualExplicitNativeChainValidIffJan02(A:BasisN)(bs:List (BasisN×BasisN)):
    actualOldValidBasisProvenance432 A bs↔valid A bs:=by
  induction bs generalizing A with
  | nil=>rfl
  | cons bc bs ih=>
    rcases bc with ⟨b,c⟩
    simp [actualOldValidBasisProvenance432,valid,ih]

theorem actualExplicitNativeChainUniqueJan02(A:BasisN)(bs:List (BasisN×BasisN))
    (h:actualOldValidBasisProvenance432 A bs):
    fromFirst (bs.map Prod.fst)=bs:=
  validChainUnique ((actualExplicitNativeChainValidIffJan02 A bs).mp h)

/-- Keep one first basis at EVERY original numbered role.
The old remainder basis at each ordinal is reconstructed
from the original global order, not multiplied by the
number of possible outside-component completions. -/
theorem actualExplicitNativeBasisFiberReconstructJan02 {Γ:Type}
    (A:BasisN)(bs:List (BasisN×BasisN))(component:Fin bs.length→Γ)
    (h:actualOldValidBasisProvenance432 A bs):
    let first:Fin bs.length→BasisN:=fun i=>(bs.get i).1
    let fiber:∀c:Γ,{i:Fin bs.length//component i=c}→BasisN:=
      (roleFiberEquiv component) first
    fromFirst (List.ofFn ((roleFiberEquiv component).symm fiber))=bs:=by
  dsimp only
  rw [Equiv.symm_apply_apply]
  have he:List.ofFn (fun i:Fin bs.length=>(bs.get i).1)=bs.map Prod.fst:=by
    rw [←List.map_ofFn,List.ofFn_get]
  rw [he]
  exact actualExplicitNativeChainUniqueJan02 A bs h

/-- Exact original mark-split legality, independent of field
values. A structurally invalid external subset chain cannot
contribute to the original signed coefficient. -/
theorem actualExplicitIllegalMarkChainZeroJan02(odd:Mark→Bool)
    (w:List (Finset Mark→Ext))(I:Finset Mark)
    (cs:List (Finset Mark×Finset Mark))(A:BasisN)(bs:List(BasisN×BasisN))
    (h:¬valid I cs):
    actualOldInheritedChosenProvenance432 odd w I cs A bs=0:=by
  induction w generalizing I cs A bs with
  | nil=>
    cases cs with
    | nil=>
      cases bs with
      | nil=>
        have hI:I≠∅:=h
        simp [actualOldInheritedChosenProvenance432,hI]
      | cons bc bs=>simp [actualOldInheritedChosenProvenance432]
    | cons ij cs=>cases bs <;> simp [actualOldInheritedChosenProvenance432]
  | cons F w ih=>
    cases cs with
    | nil=>simp [actualOldInheritedChosenProvenance432]
    | cons ij cs=>
      cases bs with
      | nil=>simp [actualOldInheritedChosenProvenance432]
      | cons bc bs=>
        by_cases hx:Disjoint ij.1 ij.2∧ij.1∪ij.2=I
        · have hn:¬valid ij.2 cs:=fun ht=>h ⟨hx.1,hx.2,ht⟩
          simp [actualOldInheritedChosenProvenance432,hx,ih ij.2 cs bc.2 bs hn]
        · simp [actualOldInheritedChosenProvenance432,hx]

theorem actualExplicitNativeMarkFiberReconstructJan02 {Γ:Type}
    (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))(component:Fin cs.length→Γ)
    (h:valid I cs):
    let first:Fin cs.length→Finset Mark:=fun i=>(cs.get i).1
    let fiber:∀c:Γ,{i:Fin cs.length//component i=c}→Finset Mark:=
      (roleFiberEquiv component) first
    fromFirst (List.ofFn ((roleFiberEquiv component).symm fiber))=cs:=by
  dsimp only
  rw [Equiv.symm_apply_apply]
  have he:List.ofFn (fun i:Fin cs.length=>(cs.get i).1)=cs.map Prod.fst:=by
    rw [←List.map_ofFn,List.ofFn_get]
  rw [he]
  exact validChainUnique h

end Step17Source.Occupied.Marked
