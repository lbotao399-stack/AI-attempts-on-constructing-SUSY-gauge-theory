import ActualOldNativeOriginalFramedRepairWitness432
import ActualOldNativeOriginalRepairWitnessReadRoster432

namespace Step17Source.Occupied.Marked
open XuGap.ActualRepairRectCuts432 XuGap.ActualRepairInstructionOrbit851
 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualReplicaParent851 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
 XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairReferenceSchedule851
 XuGap.ActualRepairReferenceGenerated851 XuGap.ActualRepairedGaugeFrame851
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualU1GaugeAdmissionU01
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩
variable {H:ℕ}(r:ℕ)
variable (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
variable (originalCubes:Finset (PeriodicRect432 n H))
local notation "PCell" => ActualPeriodicCell432 r a originalCubes

/-- Original fixed sampled frame and literal actual generated repaired
field. Its change at e is charged to fixed finite raw-plaquette roster
and a raw-only predicate determined by its complete physical reads.
No independent witness/selection or conditional probability. -/
theorem actualOldNativeFramedRepairChangedLinkRoster432
    (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (hlarge:4*H+1<n)(U:Config n)(g:XuGap.ActualFiniteSU2OverlapU01.Site n→SU2)
    (e:XuGap.ActualFiniteSU2OverlapU01.Link n)
    (T A:ℝ)(hT:0≤T)(hSmall:6*T*(4*H+1)≤A)
    (R:ℕ→ℝ)(rank:PCell→ℕ)(net:PCell→List (XuGap.ActualFiniteSU2OverlapU01.Site n→SU2))(K:ℕ)
    (hChange:gaugeFrame g
      (generatedReference (actualPeriodicCellComplex432 r a originalCubes G)
        (gaugeFrame (fun x=>(g x)⁻¹) U) A R rank net K) e≠U e):
    actualRepairWitnessStrong432 H e T U ∧
      (actualRepairWitnessFaceRoster432 H e).card≤16*(8*H+3)^4 ∧
      (actualRepairWitnessReadRoster432 H e).card≤64*(8*H+3)^4:=by
  exact ⟨actualRepairWitnessStrongOfFace432 H e T U
    (actualOldNativeFramedRepairChangedLinkStrongWitness432 r a originalCubes G hlarge U g e T A hT hSmall R rank net K hChange),
    actualRepairWitnessFaceRosterCard432 H e,actualRepairWitnessReadRosterCard432 H e⟩

#print axioms actualOldNativeFramedRepairChangedLinkRoster432
end
end Step17Source.Occupied.Marked
