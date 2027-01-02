import ActualProtectedRadialSegmentChordJan02
import ActualOldReverseRawPredictorSharedLiftGeometry432
import OriginalActualRepairPathCompatibility851
import OriginalActualRepairedGaugeFrame851

/-! The true original raw site guard uses all rooted/pair
signed routes. Local physical chord caps on their literal
stored reads, including inverse predecessors, suffice. The
genuine original lifted endpoint identities and full registered
read inclusion are explicit; no shortest-period replacement
or global weak field. Native replay pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualRepairedGaugeFrame851
  XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

/-- Exact local variant of original actualRouteRelativeChord,
on the true stored route occurrence read list. This is the
physical one-argument normalized chord, not the separate
two-matrix Frobenius chord. -/
theorem actualLocalSignedRouteChordCapJan02(U:Config n)(x:Site n)(p:List Step)(D:ℝ)
    (h:∀e∈actualRouteReads x p,XuGap.ActualNativeCurvatureChord851.chord (U e)≤D):
    XuGap.ActualNativeCurvatureChord851.chord (signedTransport U x p)≤(p.length:ℝ)*D:=by
  induction p generalizing x with
  | nil=>simp [signedTransport,actualPhysicalChordOneJan02]
  | cons s p ih=>
    have hs: XuGap.ActualNativeCurvatureChord851.chord (stepUnit U x s)≤D:=by
      have hh:=h (stepStoredLink x s) (by simp [actualRouteReads])
      rcases s with j|j
      · simpa [stepUnit,stepStoredLink] using hh
      · simpa [stepUnit,stepStoredLink,chordInv] using hh
    have hp:=ih (stepEnd x s) (fun e he=>h e (by simp [actualRouteReads,he]))
    simp only [signedTransport,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (nativeChordMul _ _).trans (by nlinarith)

section RawSite
variable {Patch Order TagA TagB Box Edge Face:Type*}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n)(m:=m)(Patch:=Patch)(Order:=Order)
  (TagA:=TagA)(TagB:=TagB)(Box:=Box)(Edge:=Edge)(Face:=Face) JN)

/-- Actual original raw siteOK on the actual physical radial
input U follows from the original complete all-order local
guard routes in a fixed frame. hRootEnd and hPairEnd are
the actual original common lifted endpoint receipts. The
true physical length budget includes all three root/pair
occurrences in this original condition. -/
theorem actualRawSiteOKFromLocalFrameChordJan02
    (U:Config n)(g:Site n→SU2)(y:Site m)(D:ℝ)
    (hRootEnd:∀i σ,endSigned (G.site y (G.root y)) (G.rootPath y i σ)=G.site y i)
    (hPairEnd:∀i j o,endSigned (G.site y i) (G.pairPath y i j o)=G.site y j)
    (hRootRead:∀i σ e,e∈actualRouteReads (G.site y (G.root y)) (G.rootPath y i σ)→
      XuGap.ActualNativeCurvatureChord851.chord (gaugeFrame g U e)≤D)
    (hPairRead:∀i j o e,e∈actualRouteReads (G.site y i) (G.pairPath y i j o)→
      XuGap.ActualNativeCurvatureChord851.chord (gaugeFrame g U e)≤D)
    (hBudget:∀i j o σ,
      (((G.rootPath y i σ).length:ℝ)+(G.pairPath y i j o).length+
        (G.rootPath y j σ).length)*D<G.δF):
    rawSiteOK432 G U y:=by
  intro i j o σ
  let W:=gaugeFrame g U
  have hi:XuGap.ActualNativeCurvatureChord851.chord (rawRoot432 G W y i σ)≤
      ((G.rootPath y i σ).length:ℝ)*D:=
    actualLocalSignedRouteChordCapJan02 W _ _ D (hRootRead i σ)
  have hj:XuGap.ActualNativeCurvatureChord851.chord (rawRoot432 G W y j σ)≤
      ((G.rootPath y j σ).length:ℝ)*D:=
    actualLocalSignedRouteChordCapJan02 W _ _ D (hRootRead j σ)
  have hp:XuGap.ActualNativeCurvatureChord851.chord (rawPair432 G W y i j o)≤
      ((G.pairPath y i j o).length:ℝ)*D:=
    actualLocalSignedRouteChordCapJan02 W _ _ D (hPairRead i j o)
  have he:rawRoot432 G W y i σ*rawPair432 G W y i j o*(rawRoot432 G W y j σ)⁻¹=
      g (G.site y (G.root y))*(rawRoot432 G U y i σ*rawPair432 G U y i j o*
        (rawRoot432 G U y j σ)⁻¹)*(g (G.site y (G.root y)))⁻¹:=by
    unfold W rawRoot432 rawPair432
    simp only [gaugeFrameRoute,hRootEnd,hPairEnd]
    group
  have hc:XuGap.ActualNativeCurvatureChord851.chord
      (rawRoot432 G W y i σ*rawPair432 G W y i j o*(rawRoot432 G W y j σ)⁻¹)=
      XuGap.ActualNativeCurvatureChord851.chord
      (rawRoot432 G U y i σ*rawPair432 G U y i j o*(rawRoot432 G U y j σ)⁻¹):=by
    rw [he,chordConj]
  rw [←hc]
  have h1:=nativeChordMul (rawRoot432 G W y i σ) (rawPair432 G W y i j o)
  have h2:=nativeChordMul (rawRoot432 G W y i σ*rawPair432 G W y i j o)
    (rawRoot432 G W y j σ)⁻¹
  rw [chordInv] at h2
  exact (h2.trans (by linarith [h1,hi,hj,hp])).trans_lt (hBudget i j o σ)

end RawSite
end
end Step17Source.Occupied.Marked
