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
section ActualAllOrder
open XuGap.ActualNativeCanonicalLiftPath851

/-- True ordered integer lift length, before periodic
evaluation. This counts the actual path, not a shortest route. -/
theorem actualProtectedOrderedRouteLengthJan02(σ:FrameOrder)(v:LiftVector):
    (actualOrderedLiftRoute σ v).length=∑i:Fin 4,(v i).natAbs:=by
  calc
    _=∑i:Fin 4,(v (σ i)).natAbs:=by
      simp [actualOrderedLiftRoute,axisRoute,Fin.sum_univ_four,Nat.add_assoc]
    _=_:=Equiv.sum_comp σ (fun i=>(v i).natAbs)

variable {J:Type*}[Fintype J]
/-- Complete original all-order frame test on the true common
lift. Every required stored read is in the actual original
all-order read roster by its own native route theorem. The
actual original root and pair endpoint identities cancel the
fixed frame exactly, and the true route-length sum is <=16H.
For the actual radial fine cap D=12R the literal weak budget
is 192 H R < delta, after the original physical delay. -/
theorem actualAllOrderFrameGuardLocalChordJan02
    (U:Config n)(g:Site n→SU2)(root:Site n)(lift:J→LiftVector)
    (H:ℕ)(D δ:ℝ)(hD:0≤D)
    (hLift:∀i j,(lift i j).natAbs≤H)
    (hRead:∀e∈actualFrameAllOrderTestReads root lift,
      XuGap.ActualNativeCurvatureChord851.chord (gaugeFrame g U e)≤D)
    (hBudget:16*(H:ℝ)*D<δ):
    actualAllOrderFrameGuard U root lift δ:=by
  intro σ π i j
  let p:=actualOrderedLiftRoute σ (lift i)
  let q:=actualOrderedLiftRoute π (lift j-lift i)
  let r:=actualOrderedLiftRoute σ (lift j)
  let xi:=endSigned root (canonicalRoute (lift i))
  let xj:=endSigned root (canonicalRoute (lift j))
  let W:=gaugeFrame g U
  have hP:(p.length:ℝ)≤4*(H:ℝ):=by
    have hh:p.length≤4*H:=by
      change (actualOrderedLiftRoute σ (lift i)).length≤4*H
      rw [actualProtectedOrderedRouteLengthJan02]
      calc
        _≤∑a:Fin 4,H:=Finset.sum_le_sum fun a _=>hLift i a
        _=_:=by simp
    exact_mod_cast hh
  have hR:(r.length:ℝ)≤4*(H:ℝ):=by
    have hh:r.length≤4*H:=by
      change (actualOrderedLiftRoute σ (lift j)).length≤4*H
      rw [actualProtectedOrderedRouteLengthJan02]
      calc
        _≤∑a:Fin 4,H:=Finset.sum_le_sum fun a _=>hLift j a
        _=_:=by simp
    exact_mod_cast hh
  have hQ:(q.length:ℝ)≤8*(H:ℝ):=by
    have hh:q.length≤8*H:=by
      change (actualOrderedLiftRoute π (lift j-lift i)).length≤8*H
      rw [actualProtectedOrderedRouteLengthJan02]
      calc
        _≤∑a:Fin 4,2*H:=Finset.sum_le_sum fun a _=>by
          change (lift j a-lift i a).natAbs≤2*H
          have hsub:(lift j a-lift i a).natAbs≤
              (lift j a).natAbs+(lift i a).natAbs:=by
            simpa [sub_eq_add_neg,Int.natAbs_neg] using
              Int.natAbs_add_le (lift j a) (-(lift i a))
          have hsum: (lift j a).natAbs+(lift i a).natAbs≤H+H:=
            Nat.add_le_add (hLift j a) (hLift i a)
          exact hsub.trans (by simpa [two_mul] using hsum)
        _=_:=by simp;ring
    exact_mod_cast hh
  have hp:XuGap.ActualNativeCurvatureChord851.chord (signedTransport W root p)≤
      (p.length:ℝ)*D:=actualLocalSignedRouteChordCapJan02 W _ _ D
    (fun e he=>hRead e (actualAllOrderPreliminaryLinkMem root lift i σ e he))
  have hq:XuGap.ActualNativeCurvatureChord851.chord (signedTransport W xi q)≤
      (q.length:ℝ)*D:=actualLocalSignedRouteChordCapJan02 W _ _ D
    (fun e he=>hRead e (actualAllOrderPairLinkMem root lift i j π e he))
  have hr:XuGap.ActualNativeCurvatureChord851.chord (signedTransport W root r)≤
      (r.length:ℝ)*D:=actualLocalSignedRouteChordCapJan02 W _ _ D
    (fun e he=>hRead e (actualAllOrderPreliminaryLinkMem root lift j σ e he))
  have ep:endSigned root p=xi:=actualOrderedRouteEndpoint root σ (lift i)
  have eq:endSigned xi q=xj:=actualOrderedRelativeEndpoint root π (lift i) (lift j)
  have er:endSigned root r=xj:=actualOrderedRouteEndpoint root σ (lift j)
  have he:signedTransport W root p*signedTransport W xi q*(signedTransport W root r)⁻¹=
      g root*(signedTransport U root p*signedTransport U xi q*(signedTransport U root r)⁻¹)*(g root)⁻¹:=by
    unfold W
    rw [gaugeFrameRoute,gaugeFrameRoute,gaugeFrameRoute,ep,eq,er]
    group
  change XuGap.ActualNativeCurvatureChord851.chord
    (signedTransport U root p*signedTransport U xi q*(signedTransport U root r)⁻¹)<δ
  have hc:XuGap.ActualNativeCurvatureChord851.chord
      (signedTransport W root p*signedTransport W xi q*(signedTransport W root r)⁻¹)=
      XuGap.ActualNativeCurvatureChord851.chord
      (signedTransport U root p*signedTransport U xi q*(signedTransport U root r)⁻¹):=by
    rw [he,chordConj]
  rw [←hc]
  have h1:=nativeChordMul (signedTransport W root p) (signedTransport W xi q)
  have h2:=nativeChordMul (signedTransport W root p*signedTransport W xi q)
    (signedTransport W root r)⁻¹
  rw [chordInv] at h2
  refine h2.trans_lt ?_
  calc
    _≤(p.length:ℝ)*D+(q.length:ℝ)*D+(r.length:ℝ)*D:=by linarith
    _≤4*(H:ℝ)*D+8*(H:ℝ)*D+4*(H:ℝ)*D:=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right hP hD)
        (mul_le_mul_of_nonneg_right hQ hD)) (mul_le_mul_of_nonneg_right hR hD)
    _=16*(H:ℝ)*D:=by ring
    _<δ:=hBudget

end ActualAllOrder

end
end Step17Source.Occupied.Marked
