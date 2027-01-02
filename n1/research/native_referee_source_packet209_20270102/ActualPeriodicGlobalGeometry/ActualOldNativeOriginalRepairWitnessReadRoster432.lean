import ActualOldNativeOriginalPeriodicChangedLinkWitness432
import OriginalActualRepairPathCompatibility851

namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualGeneratedSeedGeometry851 ActualReplicaParent851 ActualReplicaPlaquette851
 ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851 ActualU1GaugeAdmissionU01
 ActualNativeSignedRootedPredictor851 ActualNativeSignedPathStokes948
 ActualNativeGroupedPathPrice851 ActualRepairPathCompatibility851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

/-- All actual physical face anchors/ordered axis pairs capable of
witnessing a repair change at e. The finite list is chosen from the
actual native torus ball and includes every possible strong face,
not an evaluated support set. -/
def actualRepairWitnessFaceRoster432(H:ℕ)(e:ActualFiniteSU2OverlapU01.Link n):
    Finset (ActualNativeFaceSelectorBall851.Site n×(Fin 4×Fin 4)):=
  (actualSiteBall (4*H+1) (toNativeSite e.1)).product Finset.univ

theorem actualRepairWitnessFaceRosterCard432(H:ℕ)(e:ActualFiniteSU2OverlapU01.Link n):
    (actualRepairWitnessFaceRoster432 H e).card≤16*(8*H+3)^4:=by
  unfold actualRepairWitnessFaceRoster432
  change ((actualSiteBall (4*H+1) (toNativeSite e.1)) ×ˢ (Finset.univ:Finset (Fin 4×Fin 4))).card≤_
  rw [Finset.card_product,Finset.card_univ]
  have hh:=ballCard (4*H+1) (toNativeSite e.1)
  have he:2*(4*H+1)+1=8*H+3:=by omega
  rw [he] at hh
  simp only [Fintype.card_prod,Fintype.card_fin]
  simpa [Nat.mul_comm] using Nat.mul_le_mul_right 16 hh

/-- Complete stored physical read support of all witness faces.
Each literal ordered plaquette reads exactly four occurrences,
the set removes duplicates only after this roster is fixed. -/
def actualRepairWitnessReadRoster432(H:ℕ)(e:ActualFiniteSU2OverlapU01.Link n):
    Finset (ActualFiniteSU2OverlapU01.Link n):=
  (actualRepairWitnessFaceRoster432 H e).biUnion (fun f=>
    (actualRouteReads (fromNativeSite f.1) (physicalPlaquetteRoute f.2.1 f.2.2)).toFinset)

theorem actualRepairWitnessReadRosterCard432(H:ℕ)(e:ActualFiniteSU2OverlapU01.Link n):
    (actualRepairWitnessReadRoster432 H e).card≤64*(8*H+3)^4:=by
  classical
  unfold actualRepairWitnessReadRoster432
  calc
    _≤∑ f∈actualRepairWitnessFaceRoster432 H e,
        ((actualRouteReads (fromNativeSite f.1) (physicalPlaquetteRoute f.2.1 f.2.2)).toFinset).card:=
      Finset.card_biUnion_le
    _≤∑ _f∈actualRepairWitnessFaceRoster432 H e,4:=by
      apply Finset.sum_le_sum
      intro f hf
      have h:=List.toFinset_card_le (actualRouteReads (fromNativeSite f.1) (physicalPlaquetteRoute f.2.1 f.2.2))
      simpa [physicalPlaquetteRoute,actualRouteReads] using h
    _=4*(actualRepairWitnessFaceRoster432 H e).card:=by simp [Nat.mul_comm]
    _≤4*(16*(8*H+3)^4):=Nat.mul_le_mul_left 4 (actualRepairWitnessFaceRosterCard432 H e)
    _=64*(8*H+3)^4:=by ring

def actualRepairWitnessStrong432(H:ℕ)(e:ActualFiniteSU2OverlapU01.Link n)
    (T:ℝ)(U:Config n):Prop:=
  ∃f∈actualRepairWitnessFaceRoster432 H e,
    T<chord (plaquetteGroup U (fromNativeSite f.1) f.2.1 f.2.2)

theorem actualRepairWitnessStrongOfFace432(H:ℕ)(e:ActualFiniteSU2OverlapU01.Link n)
    (T:ℝ)(U:Config n)
    (h:∃x:ActualFiniteSU2OverlapU01.Site n,
      toNativeSite x∈actualSiteBall (4*H+1) (toNativeSite e.1) ∧
      ∃ i j:Fin 4,T<chord (plaquetteGroup U x i j)):
    actualRepairWitnessStrong432 H e T U:=by
  obtain ⟨x,hx,i,j,hh⟩:=h
  refine ⟨(toNativeSite x,(i,j)),Finset.mem_product.mpr ⟨hx,Finset.mem_univ _⟩,?_⟩
  have he:fromNativeSite (toNativeSite x)=x:=by
    apply siteCoordInjective
    intro j
    exact fromNativeSiteCoord (toNativeSite x) j
  simpa only [he] using hh

theorem actualRepairWitnessStrongLocal432(H:ℕ)(e:ActualFiniteSU2OverlapU01.Link n)
    (T:ℝ)(U V:Config n)
    (h:∀l∈actualRepairWitnessReadRoster432 H e,U l=V l):
    actualRepairWitnessStrong432 H e T U↔actualRepairWitnessStrong432 H e T V:=by
  classical
  have he:∀f∈actualRepairWitnessFaceRoster432 H e,
      plaquetteGroup U (fromNativeSite f.1) f.2.1 f.2.2=
      plaquetteGroup V (fromNativeSite f.1) f.2.1 f.2.2:=by
    intro f hf
    rw [←actualPlaquetteTransport U,←actualPlaquetteTransport V]
    apply actualTransportReads
    intro l hl
    exact h l (Finset.mem_biUnion.mpr ⟨f,hf,List.mem_toFinset.mpr hl⟩)
  constructor <;> rintro ⟨f,hf,hh⟩ <;> refine ⟨f,hf,?_⟩
  · rwa [←he f hf]
  · rwa [he f hf]

#print axioms actualRepairWitnessFaceRosterCard432
#print axioms actualRepairWitnessReadRosterCard432
#print axioms actualRepairWitnessStrongOfFace432
#print axioms actualRepairWitnessStrongLocal432
end
end XuGap.ActualRepairRectCuts432
