import Step05ActualNativePinnedLiftRootCandidates432
import Step05ActualNativeLiftedBasisNoAlias432

/-! Exact finite original pinned root sum uses the actual lifted
occurrence roster once for each root. For sufficiently large periods
all selected roots and every local physical polar coefficient agree. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators
variable {n:ℕ}[NeZero n]
def rawTopNativePinnedPhysicalPolar432{k:ℕ}(q:Fin k→RawTopNativeLiftedJetSlot432)
    (p:List Step)(i j:Fin 4)(c:Fin 3)(x:Site n):ℝ:=
  rawTopNativePhysicalPolarized432
    (fun A=>rawTopPhysicalCovFaceCoeff432 A x p i j k c)
    (fun t=>rawTopNativePhysicalJetBasis432 (rawTopNativePeriodizeLiftJet432 (n:=n) (q t)))

theorem rawTopNativePinnedPhysicalPolarSum432{k:ℕ}(q:Fin k→RawTopNativeLiftedJetSlot432)
    (s:Fin k)(p:List Step)(i j:Fin 4)(c:Fin 3)(P:ℕ)(hn:2*P<n)
    (hP:∀z∈rawTopNativeLiftedPinnedRoots432 (q s).1 p i j,∀a,|z a|≤(P:ℤ)):
    (∑x:Site n,rawTopNativePinnedPhysicalPolar432 q p i j c x)=
    ∑z∈rawTopNativeLiftedPinnedRoots432 (q s).1 p i j,
      rawTopNativePinnedPhysicalPolar432 q p i j c (rawTopNativePeriodizeLiftSite432 (n:=n) z):=by
  classical
  let V:=rawTopNativeLiftedPinnedRoots432 (q s).1 p i j
  rw [←Finset.sum_image (fun x hx y hy hxy=>rawTopNativeLiftSiteNoAlias432 P hn x y (hP x hx) (hP y hy) hxy)]
  rw [rawTopNativePinnedPeriodizedRoster432]
  symm
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs with hx
  · rfl
  · symm
    exact rawTopNativePhysicalCovPolarZeroOutside432 _ x p i j c s hx

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativePinnedPhysicalPolarSum432
