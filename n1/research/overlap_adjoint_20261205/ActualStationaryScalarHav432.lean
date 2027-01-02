import ActualStationaryGraphHav432
import ActualStationaryMomentInvariant432
import ActualStationaryScalarCompensationPath432
import ActualKernelReindex
import OriginalActualCompletePathMatrix948

/-! Fresh complete scalar H/translation root and read source.
The historical module of this name is absent from the tracked
reviewed tree. Reconstructed from the precise tracked R/J
consumers ActualOldCumulativeHybridScalarDifference432,
ActualOldStationaryScalarAveragedRJRead432 and the original
normalized physical scalar unit metric. The lower physical
stationary types and transform declarations are required from
their original sources. No historical byte identity or strict
native replay is asserted. The fresh explicit R candidate
may continue using its own separate canonical input incidence. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open Paper.ActualAuthorGeneratedExteriorRead432
open OriginalActualCompletePathMatrix948
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
variable {N:ℕ+}{Read:Type}

abbrev ActualFirstStationaryScalarRootKey (inc:ActualStationaryAxisIncidence N) :=
  Σ u:Paper.Lattice N,ActualStationaryScalarKey inc u

/-- Original unit metric rooted on its literal two positive
faces and relative lifted displacement. -/
structure ActualStationaryFirstUnitKey where
  shift:LiftVector
  first:ActualStationaryPlane
  second:ActualStationaryPlane

def actualStationaryFirstUnitLeft (p:ActualStationaryFirstUnitKey):
    ActualStationaryBasedCurvature :=
  ⟨[],.face p.first.val.1 p.first.val.2,1⟩

def actualStationaryFirstUnitRight (p:ActualStationaryFirstUnitKey):
    ActualStationaryBasedCurvature :=
  ⟨canonicalRoute p.shift,.face p.second.val.1 p.second.val.2,1⟩

abbrev ActualFirstStationaryUnitRootKey (N:ℕ+) :=
  Paper.Lattice N × ActualStationaryFirstUnitKey

/-- These product coordinates are the exact shape read by the
tracked original consumers: t, h, a retained root+pair key. -/
abbrev ActualStationaryScalarHKey
    (inc:ActualStationaryAxisIncidence N)
    (keep:Finset (ActualFirstStationaryScalarRootKey inc)) :=
  Paper.Lattice N × ActualStationaryHChannel × keep

abbrev ActualStationaryUnitHKey
    (keep:Finset (ActualFirstStationaryUnitRootKey N)) :=
  Paper.Lattice N × ActualStationaryHChannel × keep

def actualStationaryScalarHRoot
    (inc:ActualStationaryAxisIncidence N)
    (keep:Finset (ActualFirstStationaryScalarRootKey inc))
    (p:ActualStationaryScalarHKey inc keep):Paper.Lattice N :=
  actualStationaryHSpatial p.2.1 p.1 p.2.2.val.1

def actualStationaryUnitHRoot
    (keep:Finset (ActualFirstStationaryUnitRootKey N))
    (p:ActualStationaryUnitHKey keep):Paper.Lattice N :=
  actualStationaryHSpatial p.2.1 p.1 p.2.2.val.1

/-- Same scalar root convention as the literal original positive
contour author anchor. The fresh selected scalar root rebind
already proved this formula for the actual contour. -/
def actualFirstStationaryScalarRootSlot
    (cut u:Paper.Lattice N):Slot N :=
  slotEquiv N (u+actualCenteredCoarseShift N cut,0,0)

def actualFirstStationaryUnitRootLength
    (p:ActualFirstStationaryUnitRootKey N):ℕ :=
  (actualStationaryBasedRoute N.val (actualStationaryFirstUnitLeft p.2)).length+
  (actualStationaryBasedRoute N.val (actualStationaryFirstUnitRight p.2)).length

def actualFirstStationaryScalarRootLength
    (inc:ActualStationaryAxisIncidence N)
    (p:ActualFirstStationaryScalarRootKey inc):ℕ :=
  ∑ q:Fin 2,(actualStationaryBasedRoute N.val
      (actualStationaryScalarHit inc p.1 p.2 q)).length

/-- Exact original complete pair-loop reads, with the actual
stored positive read pullback of the selected t,h channel. -/
def actualStationaryScalarHRead
    (inc:ActualStationaryAxisIncidence N)
    (keep:Finset (ActualFirstStationaryScalarRootKey inc))
    (r:ActualStationaryLink N→List Read)
    (p:ActualStationaryScalarHKey inc keep):List Read :=
  ((List.ofFn (fun q:Fin 2=>actualStationaryBasedReads p.2.2.val.1
    (actualStationaryScalarHit inc p.2.2.val.1 p.2.2.val.2 q))).flatten).flatMap
      (r∘actualStationaryHPositiveRead p.2.1 p.1)

def actualStationaryUnitHRead
    (keep:Finset (ActualFirstStationaryUnitRootKey N))
    (r:ActualStationaryLink N→List Read)
    (p:ActualStationaryUnitHKey keep):List Read :=
  (actualStationaryBasedReads p.2.2.val.1
    (actualStationaryFirstUnitLeft p.2.2.val.2)++
   actualStationaryBasedReads p.2.2.val.1
    (actualStationaryFirstUnitRight p.2.2.val.2)).flatMap
      (r∘actualStationaryHPositiveRead p.2.1 p.1)

/-- Actual normalized scalar H/translation average on the
same finite retained pair keys. The numerical source is the
original measured pair value of the actual color/reality
array, with no sign inserted outside the oriented loops. -/
def actualStationaryScalarAveragedRBank
    (inc:ActualStationaryAxisIncidence N)(B:ActualStationaryScalarTensor N)
    (U:Paper.GaugeField N)(cut:Paper.Lattice N)(stride:ℕ)(a:ℝ)
    (keep:Finset (ActualFirstStationaryScalarRootKey inc)):
    PathMatrix (Slot N) (Slot N) where
  Path i j := {p:ActualStationaryScalarHKey inc keep //
    i=j ∧ actualFirstStationaryScalarRootSlot cut
      (actualStationaryScalarHRoot inc keep p)=i}
  finite i j := by classical infer_instance
  coef _ _ p :=
    let k:=p.val
    (1/((Fintype.card (Paper.Lattice N):ℂ)*
       (Fintype.card ActualStationaryHChannel:ℂ))) *
      actualStationaryScalarPairValue inc
        (actualStationaryHPullField k.2.1 k.1 U)
        (actualStationaryScalarColorReality B) k.2.2.val.1 k.2.2.val.2
  weight _ _ p:=Real.exp (a*stride*
    (actualFirstStationaryScalarRootLength inc p.val.2.2.val))
  weight_nonneg _ _ _:=le_of_lt (Real.exp_pos _)

end
end Step17Source.Occupied.Marked
