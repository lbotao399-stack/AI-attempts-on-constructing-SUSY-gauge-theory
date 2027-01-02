import ActualFreshSmoothProfileJan02
import ActualOldOwnerProfileFactors432
import OriginalShortFullIncidentMandatoryFrozenOwner851
import ActualCorrectedDefaultRareArgsJan02

/-! Original compulsory broad-chart owner membership for a true
active hard U argument. Numeric radius support follows from
the exact original profile on that physical link; no new hard
factor is inserted. Source-only. -/
namespace XuGap
open Step17Source.Occupied.Marked
open ActualPhysicalRowPriceBinding851 ActualNativeCurvatureChord851
  ActualChosenSeedSector851 ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
  NativeSchwartz
noncomputable section
variable {F B C K Seed:Type}[DecidableEq F][DecidableEq B][Fintype F][Fintype B]
 [Fintype Seed]
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable (X:Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))
variable (L:ℕ)(r:ℝ)(covered:Site n→Bool)(active:Link n→Bool)
variable (sites:Seed→Finset (NativeSite m))
variable (o:originalFullSeedComponent851 sites r)
def actualIntrinsicBroadProfileKeyJan02(e:Link n):ActualOldOwnerProfileKey432 F B n:=
  .inr (.inr (.inr (.inl e)))

theorem actualIntrinsicMandatoryBroadNearJan02(e:Link n)(ha:active e=true)
    (s:Seed)(hs:originalFullSeedOwner851 sites r s=o)
    (y:NativeSite m)(hy:y∈sites s)
    (hd:dist (nativeCenteredParent (m:=m) L e.1) y≤304*r):
    actualIntrinsicBroadProfileKeyJan02 (F:=F)(B:=B) e∈
      originalFullMandatoryQueries851 sites r
        actualOldOwnerProfileKind432 (actualOldOwnerProfileAnchors432 X L covered active) o:=by
  classical
  apply (originalFullMandatoryQueryMem851 sites r
    actualOldOwnerProfileKind432 (actualOldOwnerProfileAnchors432 X L covered active) o _).mpr
  refine ⟨s,hs,nativeCenteredParent (m:=m) L e.1,?_,y,hy,?_⟩
  · simp [actualIntrinsicBroadProfileKeyJan02,actualOldOwnerProfileAnchors432,
      ha,actualOldDetPhysicalAnchors432]
  · simpa [actualIntrinsicBroadProfileKeyJan02,actualOldOwnerProfileKind432,
      OriginalShortMandatoryKind851.radius] using hd

/-- Actual original per-owner mandatory chart value support:
the same whole physical three-color relative-radius read, no
new standardized coordinate or probability. -/
theorem actualIntrinsicMandatoryBroadRadiusJan02
    (χ rho:ℝ→ℝ)(δ W cchart:ℝ)
    (Sf:Finset F)(Sn:Finset B)(bad:Site n→Bool)(radius:Link n→ℝ)
    (e:Link n)(ha:active e=true)
    (hw:0<cchart*X.t)(hr:0≤radius e)
    (hχ:∀x,4≤x→χ x=0)
    (h:actualOldOwnerProfileValue432 X χ rho δ W cchart Sf Sn covered bad active radius
      (actualIntrinsicBroadProfileKeyJan02 (F:=F)(B:=B) e)≠0):
    radius e≤2*(cchart*X.t):=by
  have hp:smallProfile χ (cchart*X.t) (radius e)≠0:=by
    intro hz
    exact h (by simp [actualIntrinsicBroadProfileKeyJan02,actualOldOwnerProfileValue432,ha,hz])
  exact actualSmallProfileUpper χ (cchart*X.t) (radius e) hw hr hχ hp
end
end XuGap
