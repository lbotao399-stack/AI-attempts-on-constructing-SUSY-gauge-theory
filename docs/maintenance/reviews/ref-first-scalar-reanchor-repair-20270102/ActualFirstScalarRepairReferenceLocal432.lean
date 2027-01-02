import Step05ActualOriginalAxialPass432
import ActualOccupiedHeldPhysicalRepairPair432
import ActualFirstScalarReanchorRetainedBall432

/-! Literal first external coarse repair on the true selected
periodic rectangle instruction record. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairReferenceCell851 XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualRepairRectCuts432 XuGap.ActualRepairInstructionOrbit851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualReplicaPlaquette851
variable {n H:ℕ}[NeZero n]
variable (r:ℕ)
variable (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
variable (originalCubes:Finset (PeriodicRect432 n H))
variable (G:ActualPeriodicStratificationReceipt432 r a originalCubes)
local notation "CC"=>actualPeriodicCellComplex432 r a originalCubes G
local notation "Cell"=>ActualPeriodicCell432 r a originalCubes

/-- Same literal coarse Us from A.repaired, not independently
fitted or reselected. Local physical chord unchanged by its
original held Haar frame. -/
theorem firstScalarActualRepairedLocalEqRaw432
    (hlarge:8*H<n)(U:Config n)(gc:Site n→SU2)(fitC:Cell→Site n→SU2)
    (τ aC:ℝ)(hτ:0≤τ)(hPrice:12*(H:ℝ)*τ≤aC)(e:Link n)
    (hSmall:∀x:Site n,∀j i,j≠i→
      nativeSupDist (toNativeSite e.1) (toNativeSite x)≤4*H→
      chord (plaquetteGroup U x j i)≤τ):
    actualOccupiedReferenceField U gc CC aC fitC e=U e:=by
  have hFr:∀x:Site n,∀j i,j≠i→
      nativeSupDist (toNativeSite e.1) (toNativeSite x)≤4*H→
      chord (plaquetteGroup (gaugeFrame gc U) x j i)≤τ:=by
    intro x j i hne hd
    rw [gaugeFramePlaquetteChord]
    exact hSmall x j i hne hd
  have hRaw:=actualOriginalAxialRawLocal432 r a originalCubes G hlarge
    (gaugeFrame gc U) e τ aC hτ hPrice hFr fitC
  unfold actualOccupiedReferenceField
  change (gc e.1)⁻¹*repairedReference CC (gaugeFrame gc U) aC fitC e*
    ((gc (advance e.1 e.2))⁻¹)⁻¹=U e
  rw [hRaw]
  unfold gaugeFrame
  group

end Step17Source.Occupied.Marked.OlderReferenceFirst
