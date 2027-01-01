import Step05ActualFirstRawMarkerOriginParity432
import Step05ActualFirstTaggedRawSelectedComponentParity432
import Lean.Elab.Tactic.Omega

/-! Genuine raw marker-origin parity in one original selected
component, before and after whole raw centering. Odd count is from
the original numbered marker roster, not surviving output slots. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
variable {N:ℕ+}{Y:Type*}[DecidableEq Y]

def actualFirstRawMarkerOddCountIn432 (component:ℕ→Y)(Γ:Y)(k:ℕ):
    List (RawPhysicalMark N)→ℕ
  | []=>0
  | m::ms=>(if component k=Γ ∧ actualFirstRawMarkOdd432 m then 1 else 0)+
      actualFirstRawMarkerOddCountIn432 component Γ (k+1) ms

theorem actualFirstRawOriginComponentInputParity432 (component:ℕ→Y)(Γ:Y)(k:ℕ)
    (l:List (RawPhysicalMark N))(t:List (RawMarkedTerm N))
    (h:List.Forall₂ (fun m a=>a∈markerTerms m) l t):
    ((actualFirstRawOriginSlots432 k t).filter (fun q=>component q.1=Γ)).length%2=
      actualFirstRawMarkerOddCountIn432 component Γ k l%2:=by
  induction h generalizing k with
  | nil=>rfl
  | @cons m a l t ha htail ih=>
    have haP:=actualFirstRawMarkerTermParity432 m a ha
    have htP:=ih (k+1)
    simp only [actualFirstRawOriginSlots432,actualFirstRawMarkerOddCountIn432,
      List.filter_append,List.length_append]
    by_cases hΓ:component k=Γ
    · have hp:((a.slots.zipIdx.map fun q=>(k,q.2,q.1)).filter
          (fun q=>component q.1=Γ)).length=a.slots.length:=by
        simp [List.filter_map,Function.comp_def,hΓ,List.length_zipIdx]
      rw [hp]
      cases hm:actualFirstRawMarkOdd432 m <;> simp [hΓ,hm] at * <;> omega
    · have hp:((a.slots.zipIdx.map fun q=>(k,q.2,q.1)).filter
          (fun q=>component q.1=Γ)).length=0:=by
        simp [List.filter_map,Function.comp_def,hΓ]
      rw [hp]
      simpa [hΓ] using htP

end Step17Source.Occupied.HardTwo

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualGeneratedSeedGeometry851
variable {N M:ℕ+}{Seed K Optional:Type*}
 [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (S:ActualFiniteGasSelection (Seed:=Seed)(K:=K)(Optional:=Optional))
variable (D:ActualSelectedGasKey S→ActualOutputDecoratedRead N M)
variable (origin:ℕ→ActualSelectedGasKey S)

theorem actualFirstRawMarkerCenteredComponentParity432
    (l:List (RawPhysicalMark N))(a:List (RawMarkedTerm N))
    (ha:a∈actualFirstRawOriginChoices432 l)
    (t:ActualTaggedRawCenteredTerm432 (ActualFirstRawOriginSlot432 N))
    (ht:t∈actualFirstTaggedCenteredRaw432 (fun q=>q.2.2) (actualFirstRawOriginSlots432 0 a))
    (hn:t.scalar≠0)
    (hsite:∀q∈actualFirstRawOriginSlots432 0 a,
      Paper.fineSite q.2.2.1∈decoratedSupport N (D (origin q.1)).fine)
    (Γ:ActualPhysicalComponent N M L cutN S D):
    let component:=fun k=>actualPhysicalComponentOf N M L cutN S D (origin k)
    (t.survivors.filter (fun q=>component q.1=Γ)).length%2=
      actualFirstRawMarkerOddCountIn432 component Γ 0 l%2:=by
  classical
  intro component
  have hp:=actualFirstTaggedCenteredRawComponentParity432 L cutN S D
    (fun q=>q.2.2) (fun q=>origin q.1) (actualFirstRawOriginSlots432 0 a) t ht hn hsite Γ
  exact hp.trans (actualFirstRawOriginComponentInputParity432 component Γ 0 l a
    (actualFirstRawOriginChoiceForall432 l a ha))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstRawMarkerCenteredComponentParity432
