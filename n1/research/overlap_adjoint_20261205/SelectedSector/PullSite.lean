import SelectedSector.Exterior

/-! Transport the physical separated readings, including the
spectator-dependent radius of a finite linear combination. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeOriginalFreeSpectator947
variable {W V I : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup V] [Module ℂ V]
    (e : V ≃ₗ[ℂ] W) (T : SiteData I W)

def pullSite : SiteData I V where
  radius := T.radius
  pos := T.pos
  obs i x := (((T.obs i x).comp e.toLinearMap).flip.comp e.toLinearMap).flip
  smooth i x h v w := T.smooth i x h (e v) (e w)

theorem pullSite.obs (i : I) (x : SitePair) (v w : V) :
    (pullSite e T).obs i x v w = T.obs i x (e v) (e w) := rfl

theorem pullSite.unit (u : V) (i : I) (v : V) :
    atUnit (pullSite e T) u i v = atUnit T (e u) i (e v) := rfl

theorem pullSite.word (j : ProbeIndex I) (x : SitePair) (v w : V) :
    Finsupp.linearCombination ℂ (fun i => (pullSite e T).obs i x) j v w =
    Finsupp.linearCombination ℂ (fun i => T.obs i x) j (e v) (e w) := by
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,
    LinearMap.smul_apply,pullSite.obs]

theorem pullSite.family (i : ProbeIndex I) (x : SitePair) (v w : V) :
    (SelectedSector.family (pullSite e T)).obs i x v w =
      (SelectedSector.family T).obs i x (e v) (e w) := by
  change freeProbePair T.radius (pullSite e T).obs i x v w =
    freeProbePair T.radius T.obs i x (e v) (e w)
  unfold freeProbePair
  split
  · exact pullSite.word _ _ _ _ _ _
  · rfl

theorem pullSite.single (u : V) (j : ProbeIndex I) (v : V) :
    Finsupp.linearCombination ℂ (atUnit (pullSite e T) u) j v =
    Finsupp.linearCombination ℂ (atUnit T (e u)) j (e v) := by
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,
    LinearMap.smul_apply,pullSite.unit]

#print axioms XuGap.SelectedSector.pullSite
#print axioms XuGap.SelectedSector.pullSite.obs
#print axioms XuGap.SelectedSector.pullSite.unit
#print axioms XuGap.SelectedSector.pullSite.word
#print axioms XuGap.SelectedSector.pullSite.family
#print axioms XuGap.SelectedSector.pullSite.single
end XuGap.SelectedSector
