import ActualOldCenteredSineEllPhysicalLocal432

/-! Actual corrected centered E1 rows versus original raw eval:
direct curvature, literal raw ell and held ellc, one actual
rooted raw Q-noise. Each bound computed from the physical sine
and actual contour sources, no independent hLocal. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualPhysicalRowsBuild851 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val
variable (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
local notation "S" => actualOldDiagonalHistory432 steps
variable (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R Rf Rc:ℕ)
local notation "X" => registeredOrdinaryInput S step row v U Ubar W Q R
local notation "Ell0" => actualOldUncutFlatFineEll432 (N:=N) steps row
local notation "EllC0" => actualOldUncutFlatCoarseEll432 (M:=M) steps step row
local notation "Ell" => restrictActualRealMomentum (actualEllSymbol S row.σfine row.cdfine row.fineRoot)
local notation "Ellc" => restrictActualRealMomentum (actualEllSymbol (actualOrdinaryPoleStep S step)
  row.σout row.cdout row.outRoot)
variable (η Kf Kn Kcomp Kfine Kcoarse δ:ℝ)(hδ:0≤δ)
variable (A:ActualOldFourierContourRateReceipts432 S step row η Kf Kn Kcomp Kfine Kcoarse)
local notation "G" => actualOldGeometricRootCap432 η
local notation "CF" => 3*(Fintype.card HistTwo:ℝ)*Kfine*G
local notation "CC0" => 3*(Fintype.card HistTwo:ℝ)*Kcoarse*G
local notation "DF" => 3*(Fintype.card HistTwo:ℝ)*actualOldWeakSameCap432 η Kfine δ Rf
local notation "DC" => 3*(Fintype.card HistTwo:ℝ)*actualOldWeakSameCap432 η Kcoarse δ Rc
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
variable (Fweak:Finset (Link N.val))(Cweak:Finset (Link M.val))
local notation "Af" => actualOldCenteredFineSine432 step.L cutF U Fweak
local notation "Bc" => actualOldCenteredCoarseSine432 cutC W Cweak
local notation "kf0" => (fun q:F×Fin 3=>actualOrdinaryStationaryF1 Af
  (actualCenteredFineCoord N step.L cutF (siteEquiv N cutF q.1.1),q.1.2,q.2))
local notation "kc0" => (fun q:C×Fin 3=>actualOrdinaryStationaryF1 Bc
  (actualCenteredCoarseCoord M cutC (siteEquiv M cutC q.1.1),q.1.2,q.2))
variable (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
local notation "e0" => actualOldUncutCenteredFlatFineLinear432 steps step row data cutF cutC Af Bc
local notation "eC" => actualOldUncutCenteredFlatCoarseLinear432 steps step row cutC Bc
variable (hell:ActualOldFourierSymbolReceipt432 Ell)

theorem actualOldCenteredFineE1PhysicalSplit432(p:FC F):
    e0 (.inl p)=if p.2.1=0 then Real.sqrt row.cdfine*kf0 (p.1,p.2.2)
      else (Ell0*ᵥkf0) (p.1,p.2.2):=by
  have h:=actualOldCenteredFineE1JRead432 steps step row data cutF cutC Af Bc hell p
  unfold actualOldPhysicalJCurvature432 at h
  by_cases hp:p.2.1=0
  · simp [hp] at h ⊢
    exact_mod_cast h
  · simp only [hp,if_false] at h ⊢
    unfold actualOldUncutFlatFineEll432 Matrix.mulVec dotProduct
    rw [←Complex.ofReal_sum] at h
    exact_mod_cast h

theorem actualOldCenteredCoarseE1PhysicalSplit432(p:CC C):
    eC p=if p.2.1=0 then Real.sqrt row.cdout*kc0 (p.1,p.2.2)
      else (EllC0*ᵥkc0) (p.1,p.2.2):=by
  unfold actualOldUncutCenteredFlatCoarseLinear432
  rfl

theorem actualOldCenteredFineE1LocalReceipt432(hRf:Rf≤R)(p:FC F)
    (hFweak:∀e∈Fweak,chord (U e)≤δ)
    (hOwn:∀e∈actualRouteReads p.1.1
      (physicalPlaquetteRoute (orderedFaceAxis p.1.2 0) (orderedFaceAxis p.1.2 1)),e∈Fweak)
    (hPath:∀z:LiftVector,(canonicalRoute z).length≤Rf→
      ∀e∈actualRouteReads p.1.1 (canonicalRoute z),e∈Fweak)
    (hFace:∀q:F×Fin 3,X.ell (p.1,p.2.2) q≠0→∀e∈actualRouteReads q.1.1
      (physicalPlaquetteRoute (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1)),e∈Fweak):
    |eAll X.eval (.inl p)-e0 (.inl p)|≤
      Real.sqrt row.cdfine*(8*δ^2)+CF*(8*δ^2)+DF*(4*δ):=by
  rw [actualOldCenteredFineE1PhysicalSplit432 steps step row U cutF cutC Fweak Cweak W data hell]
  by_cases hp:p.2.1=0
  · simp [hp,eAll,Input.eval,physicalRows,registeredOrdinaryInput,faceK,Input.fineGroup,←mul_sub,abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg row.cdfine)]
    have h:=actualOldFineSineLinearCurlLocal432 step.L cutF U Fweak δ hδ hFweak p.1 p.2.2 hOwn
    nlinarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg row.cdfine),
      A.ellFineNonneg,Real.exp_nonneg (-(η/2)*(Rf:ℝ))]
  · simp only [hp,if_false,eAll,Input.eval,physicalRows,registeredOrdinaryInput]
    have h:=actualOldPhysicalFineEllLocalTaylor432 steps step row v U Ubar W Q R Rf
      η Kf Kn Kcomp Kfine Kcoarse δ hδ A cutF Fweak hRf (p.1,p.2.2) hFweak hPath hFace
    exact h.trans (by positivity)

theorem actualOldCenteredCoarseE1LocalReceipt432(hRc:Rc≤R/step.L)(p:CC C)
    (hCweak:∀e∈Cweak,chord (W e)≤δ)
    (hOwn:∀e∈actualRouteReads p.1.1
      (physicalPlaquetteRoute (orderedFaceAxis p.1.2 0) (orderedFaceAxis p.1.2 1)),e∈Cweak)
    (hPath:∀z:LiftVector,(canonicalRoute z).length≤Rc→
      ∀e∈actualRouteReads p.1.1 (canonicalRoute z),e∈Cweak)
    (hFace:∀q:C×Fin 3,X.ellc (p.1,p.2.2) q≠0→∀e∈actualRouteReads q.1.1
      (physicalPlaquetteRoute (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1)),e∈Cweak):
    |X.eval.coarse p-eC p|≤
      Real.sqrt row.cdout*(8*δ^2)+CC0*(8*δ^2)+DC*(4*δ):=by
  rw [actualOldCenteredCoarseE1PhysicalSplit432]
  by_cases hp:p.2.1=0
  · simp [hp,Input.eval,physicalRows,registeredOrdinaryInput,faceK,Input.coarseGroup,←mul_sub,abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg row.cdout)]
    have h:=actualOldCoarseSineLinearCurlLocal432 cutC W Cweak δ hδ hCweak p.1 p.2.2 hOwn
    nlinarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg row.cdout),
      A.ellCoarseNonneg,Real.exp_nonneg (-(η/2)*(Rc:ℝ))]
  · simp only [hp,if_false,Input.eval,physicalRows,registeredOrdinaryInput]
    exact (actualOldPhysicalCoarseEllLocalTaylor432 steps step row v U Ubar W Q R Rc
      η Kf Kn Kcomp Kfine Kcoarse δ hδ A cutC Cweak hRc (p.1,p.2.2) hCweak hPath hFace).trans
        (by positivity)

end
end Step17Source.Occupied.Marked
