import ActualOldRawRootedCenteredData432
import ActualOldNativeSinePathQuadratic432
import ActualOrdinaryJointPairXFromActual432

/-! One physical weak-gauge sine cochain, zero extended outside
the actual weak read rectangle. Native centered coordinates of
A and B agree with the actual stationary Q/curvature reader.
The original raw field itself is NOT zeroed or assumed weak outside.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualPhysicalRowsBuild851 XuGap.ActualU1GaugeAdmissionU01
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

def actualOldSineZeroNative432{n:ℕ}[NeZero n](U:Config n)(P:Finset (Link n))(e:Link n)(c:Fin 3):ℝ:=
  if e∈P then curvature (U e) c else 0

def actualOldCenteredFineSine432(L:ℕ)(cutF:Paper.Lattice N)(U:Config N.val)
    (P:Finset (Link N.val)):FirstStationaryPotential N:=
  fun e=>actualOldSineZeroNative432 U P
    ((actualStationaryNativeCenterEquiv N L cutF).symm e.1.1,e.1.2) e.2

def actualOldCenteredCoarseNativeEquiv432(cutC:Paper.Lattice M):Site M.val≃Paper.Lattice M:=
  (siteEquiv M cutC).trans (Equiv.addRight (-(actualCenteredCoarseShift M cutC)))

def actualOldCenteredCoarseSine432(cutC:Paper.Lattice M)(V:Config M.val)
    (P:Finset (Link M.val)):FirstStationaryPotential M:=
  fun e=>actualOldSineZeroNative432 V P
    ((actualOldCenteredCoarseNativeEquiv432 cutC).symm e.1.1,e.1.2) e.2

theorem actualOldCenteredFineSineNativeRead432(L:ℕ)(cutF:Paper.Lattice N)(U:Config N.val)
    (P:Finset (Link N.val))(e:Link N.val)(c:Fin 3):
    actualOrdinaryNativeStationaryPotential L cutF (actualOldCenteredFineSine432 L cutF U P) (e,c)=
      actualOldSineZeroNative432 U P e c:=by
  unfold actualOrdinaryNativeStationaryPotential actualOldCenteredFineSine432
  rw [(actualStationaryNativeCenterEquiv N L cutF).symm_apply_apply]

theorem actualOldCenteredCoarseSineNativeRead432(cutC:Paper.Lattice M)(V:Config M.val)
    (P:Finset (Link M.val))(e:Link M.val)(c:Fin 3):
    actualOldCenteredCoarseSine432 cutC V P
      ((actualCenteredCoarseCoord M cutC (siteEquiv M cutC e.1),e.2),c)=
      actualOldSineZeroNative432 V P e c:=by
  unfold actualOldCenteredCoarseSine432
  change actualOldSineZeroNative432 V P
    ((actualOldCenteredCoarseNativeEquiv432 cutC).symm (actualOldCenteredCoarseNativeEquiv432 cutC e.1),e.2) c=_
  rw [(actualOldCenteredCoarseNativeEquiv432 cutC).symm_apply_apply]

theorem actualOldSineZeroBound432{n:ℕ}[NeZero n](U:Config n)(P:Finset (Link n))
    (δ:ℝ)(hδ:0≤δ)(hP:∀e∈P,chord (U e)≤δ)(e:Link n)(c:Fin 3):
    |actualOldSineZeroNative432 U P e c|≤δ:=by
  unfold actualOldSineZeroNative432
  split
  · rename_i he
    exact (curvatureAbs (U e) c).trans (hP e he)
  · simpa using hδ

theorem actualOldSineZeroPathReadEq432{n:ℕ}[NeZero n](U:Config n)(P:Finset (Link n))
    (x:Site n)(p:List Step)(c:Fin 3)(hP:∀e∈actualRouteReads x p,e∈P):
    sumSigned (fun f=>actualOldSineZeroNative432 U P f c) x p=
      sumSigned (fun f=>curvature (U f) c) x p:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    simp only [sumSigned]
    rw [ih (stepEnd x s) (fun e he=>hP e (by simp [actualRouteReads,he]))]
    congr 1
    cases s with
    | inl j=>simp [stepVal,actualOldSineZeroNative432,hP (x,j) (by simp [actualRouteReads])]
    | inr j=>simp [stepVal,actualOldSineZeroNative432,hP (retreat x j,j) (by simp [actualRouteReads])]

theorem actualOldFineSineLinearCurlLocal432(L:ℕ)(cutF:Paper.Lattice N)(U:Config N.val)
    (P:Finset (Link N.val))(δ:ℝ)(hδ:0≤δ)(hP:∀e∈P,chord (U e)≤δ)
    (f:RegisteredFace N.val)(c:Fin 3)
    (hFace:∀e∈actualRouteReads f.1
      (physicalPlaquetteRoute (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)),e∈P):
    |curvature (plaquetteGroup U f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)) c-
      actualOrdinaryStationaryF1 (actualOldCenteredFineSine432 L cutF U P)
        (actualCenteredFineCoord N L cutF (siteEquiv N cutF f.1),f.2,c)|≤8*δ^2:=by
  let p:=physicalPlaquetteRoute (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)
  have h:=actualOldSineSignedPathQuadratic432 U f.1 p c δ hδ
    (fun e he=>hP e (hFace e he))
  rw [actualPlaquetteTransport] at h
  unfold actualOrdinaryStationaryF1
  change |_-actualStationaryLinearPathIntegral _ c
    (actualStationaryNativeCenterEquiv N L cutF f.1) p|≤_
  rw [←actualOrdinaryNativeStationaryPathRead432]
  simp_rw [actualOldCenteredFineSineNativeRead432]
  rw [actualOldSineZeroPathReadEq432 U P f.1 p c hFace]
  simpa [p,physicalPlaquetteRoute] using h

theorem actualOldCoarseSineLinearCurlLocal432(cutC:Paper.Lattice M)(V:Config M.val)
    (P:Finset (Link M.val))(δ:ℝ)(hδ:0≤δ)(hP:∀e∈P,chord (V e)≤δ)
    (f:RegisteredFace M.val)(c:Fin 3)
    (hFace:∀e∈actualRouteReads f.1
      (physicalPlaquetteRoute (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)),e∈P):
    |curvature (plaquetteGroup V f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)) c-
      actualOrdinaryStationaryF1 (actualOldCenteredCoarseSine432 cutC V P)
        (actualCenteredCoarseCoord M cutC (siteEquiv M cutC f.1),f.2,c)|≤8*δ^2:=by
  let p:=physicalPlaquetteRoute (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)
  have h:=actualOldSineSignedPathQuadratic432 V f.1 p c δ hδ
    (fun e he=>hP e (hFace e he))
  rw [actualPlaquetteTransport] at h
  -- L=1 centered fine shift equals actual coarse shift, so use same stored path theorem.
  change |_-actualStationaryLinearPathIntegral (actualOldCenteredCoarseSine432 cutC V P) c
    (actualStationaryNativeCenterEquiv M 1 cutC f.1) p|≤_
  rw [←actualOrdinaryNativeStationaryPathRead432]
  simp only [actualOrdinaryNativeStationaryPotential]
  simp_rw [show ∀e:Link M.val,actualStationaryNativeCenterEquiv M 1 cutC e.1=
    actualCenteredCoarseCoord M cutC (siteEquiv M cutC e.1) by intro e; rfl,
    actualOldCenteredCoarseSineNativeRead432]
  rw [actualOldSineZeroPathReadEq432 V P f.1 p c hFace]
  simpa [p,physicalPlaquetteRoute] using h

theorem actualOldNativeSignedLinearBound432{n:ℕ}[NeZero n](a:Cochain n)(δ:ℝ)(hδ:0≤δ)
    (h:∀e,|a e|≤δ)(x:Site n)(p:List Step):
    |sumSigned a x p|≤(p.length:ℝ)*δ:=by
  induction p generalizing x with
  | nil=>simp
  | cons s p ih=>
    have hs:|stepVal a x s|≤δ:=by cases s <;> simp [stepVal,h]
    rw [sumSigned]
    exact (abs_add_le _ _).trans (by simp;linarith [ih (stepEnd x s)])

theorem actualOldCenteredFineSineCurlGlobalBound432(L:ℕ)(cutF:Paper.Lattice N)(U:Config N.val)
    (P:Finset (Link N.val))(δ:ℝ)(hδ:0≤δ)(hP:∀e∈P,chord (U e)≤δ)
    (f:RegisteredFace N.val)(c:Fin 3):
    |actualOrdinaryStationaryF1 (actualOldCenteredFineSine432 L cutF U P)
      (actualCenteredFineCoord N L cutF (siteEquiv N cutF f.1),f.2,c)|≤4*δ:=by
  let p:=physicalPlaquetteRoute (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)
  unfold actualOrdinaryStationaryF1
  change |actualStationaryLinearPathIntegral _ c (actualStationaryNativeCenterEquiv N L cutF f.1) p|≤_
  rw [←actualOrdinaryNativeStationaryPathRead432]
  simp_rw [actualOldCenteredFineSineNativeRead432]
  simpa [p,physicalPlaquetteRoute] using actualOldNativeSignedLinearBound432
    (fun e=>actualOldSineZeroNative432 U P e c) δ hδ
    (fun e=>actualOldSineZeroBound432 U P δ hδ hP e c) f.1 p

theorem actualOldCenteredCoarseSineCurlGlobalBound432(cutC:Paper.Lattice M)(V:Config M.val)
    (P:Finset (Link M.val))(δ:ℝ)(hδ:0≤δ)(hP:∀e∈P,chord (V e)≤δ)
    (f:RegisteredFace M.val)(c:Fin 3):
    |actualOrdinaryStationaryF1 (actualOldCenteredCoarseSine432 cutC V P)
      (actualCenteredCoarseCoord M cutC (siteEquiv M cutC f.1),f.2,c)|≤4*δ:=by
  let p:=physicalPlaquetteRoute (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)
  unfold actualOrdinaryStationaryF1
  change |actualStationaryLinearPathIntegral _ c (actualStationaryNativeCenterEquiv M 1 cutC f.1) p|≤_
  rw [←actualOrdinaryNativeStationaryPathRead432]
  simp only [actualOrdinaryNativeStationaryPotential]
  simp_rw [show ∀e:Link M.val,actualStationaryNativeCenterEquiv M 1 cutC e.1=
    actualCenteredCoarseCoord M cutC (siteEquiv M cutC e.1) by intro e; rfl,
    actualOldCenteredCoarseSineNativeRead432]
  simpa [p,physicalPlaquetteRoute] using actualOldNativeSignedLinearBound432
    (fun e=>actualOldSineZeroNative432 V P e c) δ hδ
    (fun e=>actualOldSineZeroBound432 V P δ hδ hP e c) f.1 p


end
end Step17Source.Occupied.Marked
