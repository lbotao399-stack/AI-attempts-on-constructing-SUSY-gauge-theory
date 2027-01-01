import Step05ActualFirstTaggedCenteredRawContactJoin432
import Step05ActualTaggedRawCenterComponentParity432
import ActualLemma11UsedComponentGaussian432

/-! Actual selected original component parity of the literal raw
whole-centering roster. The selected bank is the actual augmented
bank if route/read enlargement has already been constructed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.NativePair
open Step17Source.Occupied.Reindex
open XuGap.ActualU2PairParticleHole XuGap.ActualU2LinearParticleHole
open XuGap.ActualU2FieldExteriorRepresentation
open XuGap.ActualGeneratedSeedGeometry851
variable {N M:ℕ+}{I Seed K Optional:Type*}
 [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (S:ActualFiniteGasSelection (Seed:=Seed)(K:=K)(Optional:=Optional))
variable (D:ActualSelectedGasKey S→ActualOutputDecoratedRead N M)
variable (slot:I→Paper.Component N)(origin:I→ActualSelectedGasKey S)

theorem actualFirstTaggedCenteredRawComponentParity432
    (l:List I)(t:ActualTaggedRawCenteredTerm432 I)
    (ht:t∈actualFirstTaggedCenteredRaw432 slot l)(hn:t.scalar≠0)
    (hsite:∀i∈l,Paper.fineSite (slot i).1∈decoratedSupport N (D (origin i)).fine)
    (Γ:ActualPhysicalComponent N M L cutN S D):
    let component:=fun i=>actualPhysicalComponentOf N M L cutN S D (origin i)
    (t.survivors.filter (fun i=>component i=Γ)).length%2=
      (l.filter (fun i=>component i=Γ)).length%2:=by
  classical
  intro component
  apply actualTaggedRawCenterComponentParity432 component Γ l t.survivors t.contacts
    (actualFirstTaggedCenteredRawOriginPartition432 slot l t ht)
  intro p hp
  apply (actualPhysicalComponentOf_exact N M L cutN S D _ _).mpr
  exact actualFirstTaggedCenteredRawContactJoin432 L cutN slot origin D l t ht hn p hp hsite

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstTaggedCenteredRawComponentParity432
