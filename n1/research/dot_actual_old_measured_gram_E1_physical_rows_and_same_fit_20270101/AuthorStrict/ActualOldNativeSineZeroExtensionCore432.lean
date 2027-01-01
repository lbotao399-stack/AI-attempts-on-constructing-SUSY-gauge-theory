import ActualOldNativeSinePathQuadraticCore432
import ActualOldNativeRealE1Core432
import OriginalActualRepairPathCompatibility851
import OriginalActualPhysicalRowsBuild851

/-! Literal original physical sine zero extension, native actual sorted
face curl and true local weak comparison. No Paper-coordinate conversion
or global weak raw field. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualPhysicalRowsBuild851
noncomputable section
open scoped BigOperators Matrix
def actualOldSineZeroNative432{n:ℕ}[NeZero n](U:Config n)(P:Finset (Link n))(e:Link n)(c:Fin 3):ℝ:=
  if e∈P then curvature (U e) c else 0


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
    | inl j=>simp [stepVal,actualOldSineZeroNative432,hP (x,j) (by simp [actualRouteReads,stepStoredLink])]
    | inr j=>simp [stepVal,actualOldSineZeroNative432,hP (retreat x j,j) (by simp [actualRouteReads,stepStoredLink])]


variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
def actualOldNativeSineZeroField432(U:Config N.val)(P:Finset (Link N.val))
    (x:Site N.val)(i:Fin 4×Fin 3):ℝ:=actualOldSineZeroNative432 U P (x,i.1) i.2
theorem actualOldNativePlaquetteLinearRead432(A:Cochain N.val)(x:Site N.val)(j i:Fin 4):
    sumSigned A x (physicalPlaquetteRoute j i)=curl A x j i:=by
  unfold physicalPlaquetteRoute curl
  simp only [sumSigned,stepVal,stepEnd]
  rw [XuGap.ActualNativeAdditiveAxialCurl851.advance_comm x j i,retreat_advance,retreat_advance]
  ring
theorem actualOldNativeSineCurlBound432(U:Config N.val)(P:Finset (Link N.val))
    (δ:ℝ)(hδ:0≤δ)(hP:∀e∈P,chord (U e)≤δ)
    (f:RegisteredFace N.val×Fin 3):
    |actualOldNativeRealCurl432 (actualOldNativeSineZeroField432 U P) f|≤4*δ:=by
  unfold actualOldNativeRealCurl432 actualOldNativeSineZeroField432
  dsimp only
  have h:=actualOldSineZeroBound432 U P δ hδ hP
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp (h (f.1.1,orderedFaceAxis f.1.2 0) f.2)).1,
    (abs_le.mp (h (f.1.1,orderedFaceAxis f.1.2 0) f.2)).2,
    (abs_le.mp (h (advance f.1.1 (orderedFaceAxis f.1.2 0),orderedFaceAxis f.1.2 1) f.2)).1,
    (abs_le.mp (h (advance f.1.1 (orderedFaceAxis f.1.2 0),orderedFaceAxis f.1.2 1) f.2)).2,
    (abs_le.mp (h (advance f.1.1 (orderedFaceAxis f.1.2 1),orderedFaceAxis f.1.2 0) f.2)).1,
    (abs_le.mp (h (advance f.1.1 (orderedFaceAxis f.1.2 1),orderedFaceAxis f.1.2 0) f.2)).2,
    (abs_le.mp (h (f.1.1,orderedFaceAxis f.1.2 1) f.2)).1,
    (abs_le.mp (h (f.1.1,orderedFaceAxis f.1.2 1) f.2)).2]
theorem actualOldNativeSineCurlLocal432(U:Config N.val)(P:Finset (Link N.val))
    (δ:ℝ)(hδ:0≤δ)(hP:∀e∈P,chord (U e)≤δ)
    (f:RegisteredFace N.val×Fin 3)
    (hFace:∀e∈actualRouteReads f.1.1
      (physicalPlaquetteRoute (orderedFaceAxis f.1.2 0) (orderedFaceAxis f.1.2 1)),e∈P):
    |curvature (plaquetteGroup U f.1.1 (orderedFaceAxis f.1.2 0)
        (orderedFaceAxis f.1.2 1)) f.2-
      actualOldNativeRealCurl432 (actualOldNativeSineZeroField432 U P) f|≤8*δ^2:=by
  let p:=physicalPlaquetteRoute (orderedFaceAxis f.1.2 0) (orderedFaceAxis f.1.2 1)
  have h:=actualOldSineSignedPathQuadratic432 U f.1.1 p f.2 δ hδ
    (fun e he=>hP e (hFace e he))
  rw [actualPlaquetteTransport,←actualOldSineZeroPathReadEq432 U P f.1.1 p f.2 hFace] at h
  rw [actualOldNativeRealCurlRead432]
  unfold actualOldNativeSineZeroField432
  have hs:=actualOldNativePlaquetteLinearRead432 (fun e=>actualOldSineZeroNative432 U P e f.2)
    f.1.1 (orderedFaceAxis f.1.2 0) (orderedFaceAxis f.1.2 1)
  rw [←hs]
  exact h.trans_eq (by simp [p,physicalPlaquetteRoute];ring)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSineCurlBound432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSineCurlLocal432

