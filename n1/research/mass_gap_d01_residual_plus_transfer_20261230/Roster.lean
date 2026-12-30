import MassLift.Six
import MassLift.Equivalence

/-! Choose the six tests from the ordinary limit before evaluating the bare insertions. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory}
open LatticeGap.Xi (Auxiliary SepA tests corrA plusRaw plusSmear plusA PlusInA)
open LatticeDag.Xi (Tiny MassZero corr0 field0 PlusIn0 tiny_of_iterLim)
variable {P : Programme} {X : Auxiliary P} {D : Notes P.tr}
open LatticeGap.Xi (IterLim)
open LatticeDag.OneMap (Fam fam plusFam CarriesPlus)
variable {s : Selection P.R} {E : FieldNodes.Euclid P}
open Module

theorem at_least_six {I : Finset Probe} (hi : Detects s I) : 6 ≤ I.card := by
  let A : Third →ₗ[ℂ] (↥I → ℂ) := LinearMap.pi fun j => detector s j.val
  have inj : Function.Injective A := by
    intro v w h
    apply sub_eq_zero.1
    apply hi
    intro j hj
    rw [map_sub]
    exact sub_eq_zero.2 (congrFun h ⟨j,hj⟩)
  simpa only [six,Module.finrank_pi,Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_injective inj

def Panel (P : Programme) := Selection P.R → Finset Probe

def Complete (F : Panel P) : Prop :=
  ∀ s : Selection P.R, (F s).card = 6 ∧ Detects s (F s)

theorem six_tests (fr : FieldNodes.FreeLimit P E) : ∃ F : Panel P, Complete F := by
  choose F hf hs using finite_tests fr
  exact ⟨F,fun s => ⟨le_antisymm (by simpa only [six] using hf s)
    (at_least_six (hs s)),hs s⟩⟩

def SixTests (X : Auxiliary P) (F : Panel P) : Prop :=
  ∀ s : Selection P.R, ∀ j ∈ F s, Tiny fun i N =>
    source0 X (s.p i) (s.c N) j - source X (s.p i) (s.c N) j

theorem six_iff (fr : FieldNodes.FreeLimit P E) (c : CarriesPlus X)
    (b : FixedReadings P) (o : ∀ s, Ordinary X s)
    {F : Panel P} (hF : Complete F) : MassZero X ↔ SixTests X F := by
  refine ⟨fun h s j _ => pairs_necessary c h s j, ?_⟩
  intro h
  apply (sampled_iff fr c b o).2
  exact fun s => ⟨F s,by rw [(hF s).1,six],(hF s).2,h s⟩

#print axioms MassLift.at_least_six
#print axioms MassLift.Panel
#print axioms MassLift.Complete
#print axioms MassLift.six_tests
#print axioms MassLift.SixTests
#print axioms MassLift.six_iff

end MassLift
end
