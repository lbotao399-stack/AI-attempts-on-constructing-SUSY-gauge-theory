import ActualOldNativeInstalledOwnerProfile432
import ActualOldNativeParentPathLipschitzRebound432
/-! Actual literal physical owner profile anchors have bounded diameter
from the true centered parent and stored positive fine/coarse advances.
This applies to every profile label, including empty covered/inactive
anchors; original 500r owner uniqueness can therefore use r≥1. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualPhysicalRowPriceBinding851
 Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
local instance b1MandatoryProfileMetric : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
theorem actualOldNativeMandatoryCoarseAdvanceDist432
    (y:XuGap.ActualFiniteSU2OverlapU01.Site m)(j:Fin 4):dist (toNativeSite y) (toNativeSite (advance y j))≤1:=by
  classical
  change (nativeSupDist (toNativeSite y) (toNativeSite (advance y j)):ℝ)≤1
  have h:nativeSupDist (toNativeSite y) (toNativeSite (advance y j))≤1:=by
    apply Nat.find_min' (existsRadius _ _)
    refine ⟨fun i=>if j=i then 1 else 0,?_,?_⟩
    · funext i
      unfold torusShift
      change actualOldNativeCoord432 y i+((if j=i then 1 else 0:ℤ):ZMod m)=
        actualOldNativeCoord432 (advance y j) i
      rw [actualOldNativeCoordAdvance432]
      split <;> simp_all
    · intro i
      by_cases h:j=i <;> norm_num [h]
  exact_mod_cast h
variable {F B C K:Type}[Fintype F][Fintype B][Fintype C][Fintype K]
 [DecidableEq F][DecidableEq B][DecidableEq C][DecidableEq K]
variable (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K)) (L:ℕ)
theorem actualOldNativeMandatoryFineRootDist432
    (hn:n=L*m)(p:F)(x:NativeSite m)(hx:x∈physicalFineIncident X L p):
    dist (nativeCenteredParent (m:=m) L (X.fx p)) x≤2:=by
  classical
  simp only [physicalFineIncident,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with h|h|h|h
  · subst x; simp
  · subst x; exact (actualOldNativeParentAdvanceDist432 L hn (X.fx p) (X.fμ p)).trans (by norm_num)
  · subst x; exact (actualOldNativeParentAdvanceDist432 L hn (X.fx p) (X.fν p)).trans (by norm_num)
  · subst x
    have h1:=actualOldNativeParentAdvanceDist432 L hn (X.fx p) (X.fμ p)
    have h2:=actualOldNativeParentAdvanceDist432 L hn (advance (X.fx p) (X.fμ p)) (X.fν p)
    linarith [dist_triangle (nativeCenteredParent (m:=m) L (X.fx p))
      (nativeCenteredParent (m:=m) L (advance (X.fx p) (X.fμ p)))
      (nativeCenteredParent (m:=m) L (advance (advance (X.fx p) (X.fμ p)) (X.fν p)))]

theorem actualOldNativeMandatoryNoiseRootDist432
    (b:B)(x:NativeSite m)(hx:x∈physicalNoiseIncident X b):
    dist (toNativeSite (X.bond b).1) x≤1:=by
  classical
  simp only [physicalNoiseIncident,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with h|h
  · subst x; simp
  · subst x; exact actualOldNativeMandatoryCoarseAdvanceDist432 (X.bond b).1 (X.bond b).2

theorem actualOldNativeMandatoryLinkRootDist432
    (hn:n=L*m)(e:Link n)(x:NativeSite m)(hx:x∈actualOldNativeDetPhysicalAnchors432 L e):
    dist (nativeCenteredParent (m:=m) L e.1) x≤1:=by
  classical
  simp only [actualOldNativeDetPhysicalAnchors432,Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with h|h
  · subst x; simp
  · subst x; exact actualOldNativeParentAdvanceDist432 L hn e.1 e.2

theorem actualOldNativeMandatoryProfileAnchorDiameter432
    (hn:n=L*m)(r:ℝ)(hr:1≤r)(covered:XuGap.ActualFiniteSU2OverlapU01.Site n→Bool)(active:Link n→Bool)
    (k:ActualOldNativeOwnerProfileKey432 F B n)(x y:NativeSite m)
    (hx:x∈actualOldNativeOwnerProfileAnchors432 X L covered active k)
    (hy:y∈actualOldNativeOwnerProfileAnchors432 X L covered active k):
    dist x y≤8*r:=by
  classical
  rcases k with p|k
  · have h1:=actualOldNativeMandatoryFineRootDist432 X L hn p x hx
    have h2:=actualOldNativeMandatoryFineRootDist432 X L hn p y hy
    linarith [dist_triangle x (nativeCenteredParent (m:=m) L (X.fx p)) y,
      dist_comm x (nativeCenteredParent (m:=m) L (X.fx p))]
  rcases k with b|k
  · have h1:=actualOldNativeMandatoryNoiseRootDist432 X b x hx
    have h2:=actualOldNativeMandatoryNoiseRootDist432 X b y hy
    linarith [dist_triangle x (toNativeSite (X.bond b).1) y,
      dist_comm x (toNativeSite (X.bond b).1)]
  rcases k with s|k
  · cases h:covered s <;> simp [actualOldNativeOwnerProfileAnchors432,h] at hx hy
    subst x; subst y; simp; linarith
  have hLink(e:Link n)(hx:x∈actualOldNativeDetPhysicalAnchors432 L e)
      (hy:y∈actualOldNativeDetPhysicalAnchors432 L e):dist x y≤8*r:=by
    have h1:=actualOldNativeMandatoryLinkRootDist432 L hn e x hx
    have h2:=actualOldNativeMandatoryLinkRootDist432 L hn e y hy
    linarith [dist_triangle x (nativeCenteredParent (m:=m) L e.1) y,
      dist_comm x (nativeCenteredParent (m:=m) L e.1)]
  rcases k with e|e
  · cases h:active e
    · simp [actualOldNativeOwnerProfileAnchors432,h] at hx
    · exact hLink e (by simpa [actualOldNativeOwnerProfileAnchors432,h] using hx)
        (by simpa [actualOldNativeOwnerProfileAnchors432,h] using hy)
  · cases h:active e
    · simp [actualOldNativeOwnerProfileAnchors432,h] at hx
    · exact hLink e (by simpa [actualOldNativeOwnerProfileAnchors432,h] using hx)
        (by simpa [actualOldNativeOwnerProfileAnchors432,h] using hy)
end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeMandatoryProfileAnchorDiameter432
