import ActualOldNativeRegisteredE1SineRows432
import ActualOldNativeSameCutRowCap432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeGroupedPathPrice851 XuGap.ActualRepairPathCompatibility851
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)
local notation "S" => actualOldDiagonalHistory432 steps
local notation "O" => actualOrdinaryPoleStep S step
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q R
local notation "Ell" => restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot)
local notation "Ellc" => restrictActualRealMomentum (actualEllSymbol O row.σout row.cdout row.outRoot)
local notation "CF" => fun η K=>3*(Fintype.card HistTwo:ℝ)*K*actualOldNativeLiftGeom432 η
local notation "DF" => fun η K δ r=>3*(Fintype.card HistTwo:ℝ)*actualOldWeakSameCap432 η K δ r
/-- Actual raw fine ell kept on original U; actual native contour and
retained read roster supply both row norms, no arbitrary hRow/hDiff. -/
theorem actualOldNativeRegisteredFineSineContourLocal432
    (P:Finset (Link N.val))(η K δ:ℝ)(hη:0<η)(hK:0≤K)(hδ:0≤δ)(r:ℕ)(hr:r≤R)
    (hc:∀z a b,|actualPhysicalFourierCoefficient Ell z a b|≤K*Real.exp (-η*(canonicalRoute z).length))
    (f:FC F)(hWeak:∀e∈P,chord (U e)≤δ)
    (hOwn:∀e∈actualRouteReads f.1.1
      (physicalPlaquetteRoute (orderedFaceAxis f.1.2 0) (orderedFaceAxis f.1.2 1)),e∈P)
    (hPath:∀z:LiftVector,(canonicalRoute z).length≤r→∀e∈actualRouteReads f.1.1 (canonicalRoute z),e∈P)
    (hSecondary:∀q:F×Fin 3,(X).ell (f.1,f.2.2) q≠0→∀e∈actualRouteReads q.1.1
      (physicalPlaquetteRoute (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1)),e∈P):
    |(X).eval.fine f-actualOldNativeRealJCurvature432 S row.σfine row.cdfine row.fineRoot
      (actualOldNativeRealCurl432 (actualOldNativeSineZeroField432 U P)) f|≤
      Real.sqrt row.cdfine*(8*δ^2)+(CF η K)*(8*δ^2)+(DF η K δ r)*(4*δ):=by
  have hRow:=actualOldNativeSameCutRowCap432 Ell η K hη hK hc U R f.1.1 f.1.2 f.2.2
  have hD:=actualOldNativeSameWeakRowCap432 Ell η K hη hK hc U R r hr δ hδ f.1.1 f.1.2 f.2.2
    (fun z hz e he=>hWeak e (hPath z hz e he))
  have hG:0≤actualOldNativeLiftGeom432 η:=by unfold actualOldNativeLiftGeom432;positivity
  have hG':0≤actualOldNativeLiftGeom432 (η/2):=by unfold actualOldNativeLiftGeom432;positivity
  exact actualOldNativeRegisteredFineSineLocal432 steps step row v U Ubar W Q R P δ
    (CF η K) (DF η K δ r) hδ (by dsimp;positivity)
    (by dsimp;unfold actualOldWeakSameCap432;positivity) f hWeak hOwn hSecondary
    (by simpa [Fintype.sum_prod_type,registeredOrdinaryInput] using hRow)
    (by simpa [Fintype.sum_prod_type,registeredOrdinaryInput,actualOldNativeUncutEllMatrix432] using hD)
/-- Same actual held W coarse ellc. -/
theorem actualOldNativeRegisteredCoarseSineContourLocal432
    (P:Finset (Link M.val))(η K δ:ℝ)(hη:0<η)(hK:0≤K)(hδ:0≤δ)(r:ℕ)(hr:r≤R/step.L)
    (hc:∀z a b,|actualPhysicalFourierCoefficient Ellc z a b|≤K*Real.exp (-η*(canonicalRoute z).length))
    (f:CC C)(hWeak:∀e∈P,chord (W e)≤δ)
    (hOwn:∀e∈actualRouteReads f.1.1
      (physicalPlaquetteRoute (orderedFaceAxis f.1.2 0) (orderedFaceAxis f.1.2 1)),e∈P)
    (hPath:∀z:LiftVector,(canonicalRoute z).length≤r→∀e∈actualRouteReads f.1.1 (canonicalRoute z),e∈P)
    (hSecondary:∀q:C×Fin 3,(X).ellc (f.1,f.2.2) q≠0→∀e∈actualRouteReads q.1.1
      (physicalPlaquetteRoute (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1)),e∈P):
    |(X).eval.coarse f-actualOldNativeRealJCurvature432 O row.σout row.cdout row.outRoot
      (actualOldNativeRealCurl432 (actualOldNativeSineZeroField432 W P)) f|≤
      Real.sqrt row.cdout*(8*δ^2)+(CF η K)*(8*δ^2)+(DF η K δ r)*(4*δ):=by
  have hRow:=actualOldNativeSameCutRowCap432 Ellc η K hη hK hc W (R/step.L) f.1.1 f.1.2 f.2.2
  have hD:=actualOldNativeSameWeakRowCap432 Ellc η K hη hK hc W (R/step.L) r hr δ hδ f.1.1 f.1.2 f.2.2
    (fun z hz e he=>hWeak e (hPath z hz e he))
  have hG:0≤actualOldNativeLiftGeom432 η:=by unfold actualOldNativeLiftGeom432;positivity
  have hG':0≤actualOldNativeLiftGeom432 (η/2):=by unfold actualOldNativeLiftGeom432;positivity
  exact actualOldNativeRegisteredCoarseSineLocal432 steps step row v U Ubar W Q R P δ
    (CF η K) (DF η K δ r) hδ (by dsimp;positivity)
    (by dsimp;unfold actualOldWeakSameCap432;positivity) f hWeak hOwn hSecondary
    (by simpa [Fintype.sum_prod_type,registeredOrdinaryInput,registeredOutEll] using hRow)
    (by simpa [Fintype.sum_prod_type,registeredOrdinaryInput,registeredOutEll,actualOldNativeUncutEllMatrix432] using hD)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredFineSineContourLocal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredCoarseSineContourLocal432
