import Step05ActualComparisonRegionOriginSlotProvenance432
import Step05ActualFirstComparisonTaggedSelectedComponentParity432
import Lean.Elab.Tactic.Omega

/-! Actual finite comparison region choices with even source words,
true local selected original comparison contact graph, yield even
surviving comparison words in every selected component. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualThreeListArgumentMatrices948
open XuGap.ActualGeneratedSeedGeometry851
variable {F Y:Type*}[DecidableEq F][DecidableEq Y]

theorem actualComparisonOriginInputEven432 (component:ℕ→Y)(Γ:Y)(k:ℕ)
    (l:List (PhysicalComparisonTerm F))
    (he:∀t∈l,t.2.length%2=0):
    ((actualComparisonRegionOriginSlots432 k l).filter (fun q=>component q.1=Γ)).length%2=0:=by
  induction l generalizing k with
  | nil=>rfl
  | cons a l ih=>
    have ha:=he a (by simp)
    have hl:=ih (k+1) (fun t ht=>he t (by simp [ht]))
    simp only [actualComparisonRegionOriginSlots432,List.filter_append,List.length_append]
    by_cases hΓ:component k=Γ
    · have hp:((a.2.zipIdx.map fun q=>(k,q.2,q.1)).filter
          (fun q=>component q.1=Γ)).length=a.2.length:=by
        simp [List.filter_map,Function.comp_def,hΓ,List.length_zipIdx]
      rw [hp]
      omega
    · have hp:((a.2.zipIdx.map fun q=>(k,q.2,q.1)).filter
          (fun q=>component q.1=Γ)).length=0:=by
        simp [List.filter_map,Function.comp_def,hΓ]
      simpa [hp] using hl

variable {N M:ℕ+}{Seed K Optional:Type*}
 [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (S:ActualFiniteGasSelection (Seed:=Seed)(K:=K)(Optional:=Optional))
variable (D:ActualSelectedGasKey S→ActualOutputDecoratedRead N M)
variable (origin:ℕ→ActualSelectedGasKey S)

theorem actualFirstComparisonRegionCenteredComponentEven432
    (regions:List (List (PhysicalComparisonTerm (Slot N))))
    (a:List (PhysicalComparisonTerm (Slot N)))
    (ha:a∈actualComparisonRegionOriginChoices432 regions)
    (he:∀t∈a,t.2.length%2=0)
    (t:ActualTaggedRawCenteredTerm432 (ActualComparisonOriginSlot432 (Slot N)))
    (ht:t∈actualComparisonTaggedOriginalRoster432 (fun q=>q.2.2) (actualComparisonRegionOriginSlots432 0 a))
    (hn:t.scalar≠0)
    (hsite:∀q∈actualComparisonRegionOriginSlots432 0 a,
      Paper.fineSite (actualComparisonPhysicalSite432 q.2.2)∈
        decoratedSupport N (D (origin q.1)).fine)
    (Γ:ActualPhysicalComponent N M L cutN S D):
    ((t.survivors).filter (fun q=>actualPhysicalComponentOf N M L cutN S D (origin q.1)=Γ)).length%2=0:=by
  classical
  have hp:=actualFirstComparisonTaggedComponentParity432 L cutN S D
    (fun q=>q.2.2) (fun q=>origin q.1) (actualComparisonRegionOriginSlots432 0 a) t ht hn hsite Γ
  exact hp.trans (actualComparisonOriginInputEven432
    (fun k=>actualPhysicalComponentOf N M L cutN S D (origin k)) Γ 0 a he)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstComparisonRegionCenteredComponentEven432
