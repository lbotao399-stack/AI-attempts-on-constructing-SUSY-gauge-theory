import ActualOldNativeRealJCurvatureLocal432
import ActualOldNativeScheduledRegisteredMismatchCore432
import ActualOldNativeRootedLinearGlobalBound432

/-! Exact native actual registered fine/coarse curvature rows use same
old raw U and held W, true ell and ellc, and complete uncut physical
sine comparator. The only numerical row receipts are the actual
cut/uncut contour norms supplied by the shared weak transport bank. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualNativeAdditiveAxialCurl851
noncomputable section
open scoped Matrix BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)
local notation "S" => actualOldDiagonalHistory432 steps
local notation "O" => actualOrdinaryPoleStep S step
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q R
theorem actualOldNativeRegisteredFineSineLocal432
    (P:Finset (Link N.val))(δ C0 D0:ℝ)(hδ:0≤δ)(hC:0≤C0)(hD:0≤D0)(f:FC F)
    (hWeak:∀e∈P,chord (U e)≤δ)
    (hOwn:∀e∈actualRouteReads f.1.1
      (physicalPlaquetteRoute (orderedFaceAxis f.1.2 0) (orderedFaceAxis f.1.2 1)),e∈P)
    (hSecondary:∀q:F×Fin 3,(X).ell (f.1,f.2.2) q≠0→∀e∈actualRouteReads q.1.1
      (physicalPlaquetteRoute (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1)),e∈P)
    (hRow:∑q,|(X).ell (f.1,f.2.2) q|≤C0)
    (hDiff:∑q,|(X).ell (f.1,f.2.2) q-
      actualOldNativeUncutEllMatrix432 S row.σfine row.cdfine row.fineRoot (f.1,f.2.2) q|≤D0):
    |(X).eval.fine f-actualOldNativeRealJCurvature432 S row.σfine row.cdfine row.fineRoot
      (actualOldNativeRealCurl432 (actualOldNativeSineZeroField432 U P)) f|≤
      Real.sqrt row.cdfine*(8*δ^2)+C0*(8*δ^2)+D0*(4*δ):=
  actualOldNativeRealJCurvatureLocal432 S row.σfine row.cdfine row.fineRoot U P δ C0 D0
    hδ hC hD (X).ell f hWeak hOwn hSecondary hRow hDiff
theorem actualOldNativeRegisteredCoarseSineLocal432
    (P:Finset (Link M.val))(δ C0 D0:ℝ)(hδ:0≤δ)(hC:0≤C0)(hD:0≤D0)(f:CC C)
    (hWeak:∀e∈P,chord (W e)≤δ)
    (hOwn:∀e∈actualRouteReads f.1.1
      (physicalPlaquetteRoute (orderedFaceAxis f.1.2 0) (orderedFaceAxis f.1.2 1)),e∈P)
    (hSecondary:∀q:C×Fin 3,(X).ellc (f.1,f.2.2) q≠0→∀e∈actualRouteReads q.1.1
      (physicalPlaquetteRoute (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1)),e∈P)
    (hRow:∑q,|(X).ellc (f.1,f.2.2) q|≤C0)
    (hDiff:∑q,|(X).ellc (f.1,f.2.2) q-
      actualOldNativeUncutEllMatrix432 O row.σout row.cdout row.outRoot (f.1,f.2.2) q|≤D0):
    |(X).eval.coarse f-actualOldNativeRealJCurvature432 O row.σout row.cdout row.outRoot
      (actualOldNativeRealCurl432 (actualOldNativeSineZeroField432 W P)) f|≤
      Real.sqrt row.cdout*(8*δ^2)+C0*(8*δ^2)+D0*(4*δ):=
  actualOldNativeRealJCurvatureLocal432 O row.σout row.cdout row.outRoot W P δ C0 D0
    hδ hC hD (X).ellc f hWeak hOwn hSecondary hRow hDiff
theorem actualOldNativeRealJCurvatureSineGlobal432
    (P:Finset (Link N.val))(δ C0:ℝ)(hδ:0≤δ)(hC:0≤C0)(f:FC F)
    (hWeak:∀e∈P,chord (U e)≤δ)
    (hRow:∑q,|actualOldNativeUncutEllMatrix432 S row.σfine row.cdfine row.fineRoot (f.1,f.2.2) q|≤C0):
    |actualOldNativeRealJCurvature432 S row.σfine row.cdfine row.fineRoot
      (actualOldNativeRealCurl432 (actualOldNativeSineZeroField432 U P)) f|≤
      (Real.sqrt row.cdfine+C0)*(4*δ):=by
  rw [actualOldNativeRealJCurvatureRowSplit432]
  by_cases h:f.2.1=0
  · rw [if_pos h,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (actualOldNativeSineCurlBound432 U P δ hδ hWeak (f.1,f.2.2))
      (Real.sqrt_nonneg _)).trans (by nlinarith)
  · rw [if_neg h]
    unfold Matrix.mulVec dotProduct
    calc
      _≤∑q,|actualOldNativeUncutEllMatrix432 S row.σfine row.cdfine row.fineRoot
        (f.1,f.2.2) q*actualOldNativeRealCurl432 (actualOldNativeSineZeroField432 U P) q|:=
        Finset.abs_sum_le_sum_abs _ _
      _≤∑q,|actualOldNativeUncutEllMatrix432 S row.σfine row.cdfine row.fineRoot (f.1,f.2.2) q| *(4*δ):=by
        apply Finset.sum_le_sum
        intro q _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (actualOldNativeSineCurlBound432 U P δ hδ hWeak q) (abs_nonneg _)
      _≤C0*(4*δ):=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right hRow (by positivity)
      _≤_:=by nlinarith [Real.sqrt_nonneg row.cdfine]
theorem actualOldNativeRootedSineNoiseGlobal432
    (hNM:N.val=step.L*M.val)(T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
    (Fweak:Finset (Link N.val))(Cweak:Finset (Link M.val))(δ:ℝ)(hδ:0≤δ)
    (hF:∀e∈Fweak,chord (U e)≤δ)(hC:∀e∈Cweak,chord (W e)≤δ)
    (K:ℕ)(hLK:step.L≤K)(q:BC B)
    (hPL:∀x y o,((actualOrderedFrameTable
      (actualFirstSharedSiteBondRecord432 N M step.L step.J T step.hL hNM q.1).rootL
      T.lift (T.order q.1.1)).pair x y o).length≤K)
    (hPR:∀x y o,((actualOrderedFrameTable
      (actualFirstSharedSiteBondRecord432 N M step.L step.J T step.hL hNM q.1).rootR
      T.lift (T.order (advance q.1.1 q.1.2))).pair x y o).length≤K):
    |actualOldNativeFlatLinearInput432 steps step row hNM T
      (actualOldNativeSineZeroField432 U Fweak) (actualOldNativeSineZeroField432 W Cweak) (.inr q)|≤
      Real.sqrt step.κ*(1+5*(K:ℝ))*δ:=by
  unfold actualOldNativeFlatLinearInput432 actualOldNativeSineZeroField432
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hn:=actualOldNativeRootedRecordGlobalBound432 step.hL
    (actualFirstSharedSiteBondRecord432 N M step.L step.J T step.hL hNM q.1)
    (fun e=>actualOldSineZeroNative432 U Fweak e q.2) δ hδ
    (fun e=>actualOldSineZeroBound432 U Fweak δ hδ hF e q.2) K hLK hPL hPR
  have hh:=actualOldSineZeroBound432 W Cweak δ hδ hC q.1 q.2
  calc
    _≤Real.sqrt step.κ*(δ+5*(K:ℝ)*δ):=mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add hh hn)) (Real.sqrt_nonneg _)
    _=_:=by ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredFineSineLocal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredCoarseSineLocal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRealJCurvatureSineGlobal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRootedSineNoiseGlobal432
