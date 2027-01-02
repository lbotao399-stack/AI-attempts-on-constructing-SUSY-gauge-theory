import OriginalActualGeneratedAncillaryQueryCounts851
import OriginalActualTypedSeedGeometry851

/-! Actual ordinary old mandatory paired-log labels are physical
link blocks, each complete three-color trace on that same link.
Both endpoint projected anchors enter H200 test. Frozen physical
links count once. Source-only; actual centered predecessor geometry
supplies the endpoint distance, not arbitrary chart counts. -/
noncomputable section
namespace XuGap
open ActualGeneratedSeedGeometry851 ActualGeneratedOwnerModulus851
  ActualGeneratedAncillaryQueryCounts851 ActualOwnerAncillaryCount851
  ActualSeedOwnerCardinality851 ActualFiniteSU2OverlapU01 NativeSchwartz
open scoped BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {Seed:Type}[Fintype Seed]

def actualOldDetPhysicalAnchors432 (L:ℕ)(e:Link n):Finset (NativeSite m):=
  {nativeCenteredParent L e.1,nativeCenteredParent L (advance e.1 e.2)}

theorem actualOldDetPhysicalRepresentative432 (L:ℕ)(r:ℝ)(hr:1≤r)
    (hstep:∀e:Link n,dist (nativeCenteredParent (m:=m) L e.1)
      (nativeCenteredParent (m:=m) L (advance e.1 e.2))≤1):
    ∀ (e:Link n) (x:NativeSite m),x∈actualOldDetPhysicalAnchors432 (n:=n) (m:=m) L e→
      dist (nativeCenteredParent (m:=m) L e.1) x≤38*r:=by
  classical
  intro e x hx
  simp only [actualOldDetPhysicalAnchors432,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with rfl|rfl
  · simp; linarith
  · exact (hstep e).trans (by linarith)

theorem actualOldGeneratedPhysicalDetCount432
    (sites:Seed→Finset (NativeSite m))(r:ℝ)(hr:1≤r)
    (C0:originalFullSeedComponent851 sites r)
    (b Ninc L:ℕ)(hL:0<L)(hn:n=L*m)(hb:500*r≤(b:ℝ))
    (hi:∀s,(sites s).card≤Ninc):
    (generatedDetRows sites r C0 (actualOldDetPhysicalAnchors432 (n:=n) (m:=m) L)).card≤
      L^4*4*(Ninc*(2*b+1)^4*nativeOwnerCount sites r C0):=by
  classical
  have hstep:∀e:Link n,dist (nativeCenteredParent (m:=m) L e.1)
      (nativeCenteredParent (m:=m) L (advance e.1 e.2))≤1:=by
    intro e
    change (ActualNativeFaceSelectorBall851.nativeSupDist (nativeCenteredParent (m:=m) L e.1) (nativeCenteredParent (m:=m) L (advance e.1 e.2)):ℝ) ≤ 1
    exact_mod_cast ActualTypedSeedBall851.parentAdvanceNear (m:=m) L hn e.1 e.2
  let A:=generatedDetRows sites r C0 (actualOldDetPhysicalAnchors432 (n:=n) (m:=m) L)
  have hc:=actualFineOwnerLinksCount L hL hn (actualOwnerBallUnion sites r C0 b) A
    (fun e he=>actualRepresentativeNearOwnerBall sites r (by linarith) C0 b hb
      (fun _=>.pairedWindowLog) (actualOldDetPhysicalAnchors432 (n:=n) (m:=m) L)
      (fun e=>nativeCenteredParent (m:=m) L e.1)
      (actualOldDetPhysicalRepresentative432 L r hr hstep) e he)
  exact hc.trans (Nat.mul_le_mul_left _ (actualOwnerBallUnionCount sites r C0 b Ninc hi))

end XuGap
#print axioms XuGap.actualOldGeneratedPhysicalDetCount432
