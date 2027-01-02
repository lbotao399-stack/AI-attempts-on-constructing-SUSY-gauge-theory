import ActualOldNativeOriginalPeriodicChangedLinkWitness432
import ActualOldNativeOriginalGeneratedReferenceCap432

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

/-- The true original frame-undone repaired field (both fine and
coarse invocations) can only change at a stored physical link if
one genuine raw physical strong face occurs in its bounded box.
The sampled Haar frame has no effect on the threshold or witness. -/
theorem actualOldNativeFramedRepairChangedLinkStrongWitness432
    (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
    (hlarge:4*H+1<n)(U:Config n)(g:XuGap.ActualFiniteSU2OverlapU01.Site n→SU2)(e:XuGap.ActualFiniteSU2OverlapU01.Link n)
    (T A:ℝ)(hT:0≤T)(hSmall:6*T*(4*H+1)≤A)
    (R:ℕ→ℝ)(rank:PCell→ℕ)(net:PCell→List (XuGap.ActualFiniteSU2OverlapU01.Site n→SU2))(K:ℕ)
    (hChange:gaugeFrame g
      (generatedReference (actualPeriodicCellComplex432 r a originalCubes G)
        (gaugeFrame (fun x=>(g x)⁻¹) U) A R rank net K) e≠U e):
    ∃x:XuGap.ActualFiniteSU2OverlapU01.Site n, toNativeSite x∈actualSiteBall (4*H+1) (toNativeSite e.1) ∧
      ∃ i j:Fin 4,T<chord (plaquetteGroup U x i j):=by
  let Uraw:=gaugeFrame (fun x=>(g x)⁻¹) U
  have he:generatedReference (actualPeriodicCellComplex432 r a originalCubes G)
      Uraw A R rank net K e≠Uraw e:=by
    intro hh
    apply hChange
    change g e.1*generatedReference (actualPeriodicCellComplex432 r a originalCubes G)
      Uraw A R rank net K e*(g (advance e.1 e.2))⁻¹=U e
    rw [hh]
    dsimp [Uraw,gaugeFrame]
    group
  obtain ⟨x,hx,i,j,h⟩:=actualRepairChangedLinkStrongWitness432 r a originalCubes G hlarge Uraw e T A hT hSmall R rank net K he
  refine ⟨x,hx,i,j,?_⟩
  simpa only [Uraw,gaugeFramePlaquetteChord] using h

#print axioms actualOldNativeFramedRepairChangedLinkStrongWitness432
end
end Step17Source.Occupied.Marked
