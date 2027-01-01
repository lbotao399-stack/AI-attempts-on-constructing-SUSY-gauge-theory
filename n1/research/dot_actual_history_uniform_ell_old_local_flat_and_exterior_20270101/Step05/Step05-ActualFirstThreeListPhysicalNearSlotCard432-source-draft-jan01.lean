import ActualAuthorGeneratedExteriorRead432
import OriginalActualThreeListArgumentMatrices948

/-! Distinct surviving physical three-list source keys: raw has one
tag, inherited and comparison each have two signed tags. Each true
MID physical site has exactly 5*4*3=60 potential keys. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators

def actualFirstThreeListTagSlot432 {F:Type*}:ActualSlots F→Fin 5×F
  | .inl p=>(0,p)
  | .inr (.inl (.inl p))=>(1,p)
  | .inr (.inl (.inr p))=>(2,p)
  | .inr (.inr (.inl p))=>(3,p)
  | .inr (.inr (.inr p))=>(4,p)

theorem actualFirstThreeListTagSlotInjective432 {F:Type*}:
    Function.Injective (actualFirstThreeListTagSlot432 (F:=F)):=by
  rintro (a|((a|a)|(a|a))) (b|((b|b)|(b|b))) <;>
    simp [actualFirstThreeListTagSlot432] <;> decide

def actualFirstThreeListSite432 (N:ℕ+)(k:ActualSlots (Slot N)):Paper.Lattice N:=
  ((slotEquiv N).symm (actualFirstThreeListTagSlot432 k).2).1

def actualFirstThreeListSiteNearCodes432 (N:ℕ+){n:ℕ}
    (key:Fin n↪ActualSlots (Slot N))(H:Finset (Paper.Lattice N))
    (near:Finset (Fin n))(hnear:∀i∈near,actualFirstThreeListSite432 N (key i)∈H):
    near→((↑H:Type)×Fin 5×Fin 4×Fin 3):=fun i=>
  let a:=actualFirstThreeListTagSlot432 (key i.1)
  let p:Paper.Component N:=(slotEquiv N).symm a.2
  (⟨p.1,hnear i.1 i.2⟩,a.1,p.2.1,p.2.2)

theorem actualFirstThreeListSiteNearCard432 (N:ℕ+){n:ℕ}
    (key:Fin n↪ActualSlots (Slot N))(H:Finset (Paper.Lattice N))
    (near:Finset (Fin n))(hnear:∀i∈near,actualFirstThreeListSite432 N (key i)∈H):
    near.card≤60*H.card:=by
  classical
  have hi:Function.Injective (actualFirstThreeListSiteNearCodes432 N key H near hnear):=by
    intro i j hp
    apply Subtype.ext
    apply key.injective
    apply actualFirstThreeListTagSlotInjective432
    apply Prod.ext
    · exact congrArg (fun z=>z.2.1) hp
    · apply (slotEquiv N).symm.injective
      apply Prod.ext
      · exact congrArg (fun z=>z.1.val) hp
      · apply Prod.ext
        · exact congrArg (fun z=>z.2.2.1) hp
        · exact congrArg (fun z=>z.2.2.2) hp
  have h:=Fintype.card_le_of_injective _ hi
  simp only [Fintype.card_coe, Fintype.card_prod,Fintype.card_fin] at h
  omega

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstThreeListSiteNearCard432
