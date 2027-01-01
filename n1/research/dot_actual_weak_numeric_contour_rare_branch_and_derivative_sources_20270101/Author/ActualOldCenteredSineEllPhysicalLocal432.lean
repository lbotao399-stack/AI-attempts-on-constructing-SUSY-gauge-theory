import ActualOldCenteredSineNoiseGlobal432
import ActualOldUncutFlatContourRowCap432

/-! True local secondary curvature row comparison. One cut row
times actual supported curvature Taylor remainder, plus complete
cut-vs-flat row difference times globally bounded zero-extended
linear curl. Literal raw ell (U) and held ellc (W), not Ubar.
No arbitrary numerical hLocal. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairPathCompatibility851
  XuGap.ActualPhysicalRowsBuild851 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowPriceBinding851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "C" => RegisteredFace M.val

theorem actualOldPhysicalLinearRowDiff432{I J:Type}[Fintype I][Fintype J]
    (L L0:Matrix I J ℝ)(k k0:J→ℝ)(i:I)(C D K0 E:ℝ)(hK:0≤K0)(hE:0≤E)
    (hRow:∑j,|L i j|≤C)(hDiff:∑j,|L i j-L0 i j|≤D)
    (hFlat:∀j,|k0 j|≤K0)(hLocal:∀j,L i j≠0→|k j-k0 j|≤E):
    |(L*ᵥk) i-(L0*ᵥk0) i|≤C*E+D*K0:=by
  have hval:(L*ᵥk) i-(L0*ᵥk0) i=
      (∑j,L i j*(k j-k0 j))+(∑j,(L i j-L0 i j)*k0 j):=by
    unfold Matrix.mulVec dotProduct
    rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hval]
  have h1:|(∑j,L i j*(k j-k0 j))|≤C*E:=by
    calc
      _≤∑j,|L i j*(k j-k0 j)|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑j,|L i j|*E:=by
        apply Finset.sum_le_sum
        intro j _
        by_cases h:L i j=0
        · simp [h]
        · rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hLocal j h) (abs_nonneg _)
      _≤_:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right hRow hE
  have h2:|(∑j,(L i j-L0 i j)*k0 j)|≤D*K0:=by
    calc
      _≤∑j,|(L i j-L0 i j)*k0 j|:=Finset.abs_sum_le_sum_abs _ _
      _≤∑j,|L i j-L0 i j|*K0:=by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hFlat j) (abs_nonneg _)
      _≤_:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right hDiff hK
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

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
local notation "kf" => (fun q:F×Fin 3=>curvature (X.fineGroup q.1) q.2)
local notation "kf0" => (fun q:F×Fin 3=>actualOrdinaryStationaryF1 Af
  (actualCenteredFineCoord N step.L cutF (siteEquiv N cutF q.1.1),q.1.2,q.2))
local notation "kc" => (fun q:C×Fin 3=>curvature (X.coarseGroup q.1) q.2)
local notation "kc0" => (fun q:C×Fin 3=>actualOrdinaryStationaryF1 Bc
  (actualCenteredCoarseCoord M cutC (siteEquiv M cutC q.1.1),q.1.2,q.2))

theorem actualOldPhysicalFineEllLocalTaylor432(hRf:Rf≤R)(p:F×Fin 3)
    (hFweak:∀e∈Fweak,chord (U e)≤δ)
    (hPath:∀z:LiftVector,(canonicalRoute z).length≤Rf→
      ∀e∈actualRouteReads p.1.1 (canonicalRoute z),e∈Fweak)
    (hFace:∀q:F×Fin 3,X.ell p q≠0→∀e∈actualRouteReads q.1.1
      (physicalPlaquetteRoute (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1)),e∈Fweak):
    |(X.ell*ᵥ kf) p-(Ell0*ᵥ kf0) p|≤CF*(8*δ^2)+DF*(4*δ):=by
  have hRow:∑q:F×Fin 3,|X.ell p q|≤CF:=
    (actualOldPhysicalEllRowReceipt432 S step row v U Ubar W Q R p).trans
      (actualOldSameFourierRowMomentCap432 Ell η Kfine A.ηpos A.ellFineNonneg A.ellFine R _)
  have hAbs:=actualOldContourAbsoluteSummable432 Ell η Kfine A.ηpos A.ellFineNonneg A.ellFine
  have hW:=actualOldSameLevelContourWeakReceipt432 Ell η Kfine A.ηpos A.ellFineNonneg A.ellFine Rf δ hδ
  have hd:=actualOldSameLevelWeakCutRow432 Ell U R Rf hRf δ hδ hAbs
    (fun a b=>(hW a b).1) p.1.1 p.1.2 p.2 (fun z hz e he=>hFweak e (hPath z hz e he))
  have hD:∑q:F×Fin 3,|X.ell p q-Ell0 p q|≤DF:=by
    simp only [Fintype.sum_prod_type,registeredOrdinaryInput,actualOldUncutFlatFineEll432]
    exact hd.trans (by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        _≤∑b:HistTwo,actualOldWeakSameCap432 η Kfine δ Rf:=Finset.sum_le_sum (fun b _=>(hW p.1.2 b).2)
        _=_:=by simp [Finset.sum_const,nsmul_eq_mul,actualOldWeakSameCap432,mul_assoc])
  exact actualOldPhysicalLinearRowDiff432 X.ell Ell0 kf kf0 p CF DF (4*δ) (8*δ^2)
    (by positivity) (by positivity) hRow hD
    (fun q=>actualOldCenteredFineSineCurlGlobalBound432 step.L cutF U Fweak δ hδ hFweak q.1 q.2)
    (fun q hq=>actualOldFineSineLinearCurlLocal432 step.L cutF U Fweak δ hδ hFweak q.1 q.2 (hFace q hq))

theorem actualOldPhysicalCoarseEllLocalTaylor432(hRc:Rc≤R/step.L)(p:C×Fin 3)
    (hCweak:∀e∈Cweak,chord (W e)≤δ)
    (hPath:∀z:LiftVector,(canonicalRoute z).length≤Rc→
      ∀e∈actualRouteReads p.1.1 (canonicalRoute z),e∈Cweak)
    (hFace:∀q:C×Fin 3,X.ellc p q≠0→∀e∈actualRouteReads q.1.1
      (physicalPlaquetteRoute (orderedFaceAxis q.1.2 0) (orderedFaceAxis q.1.2 1)),e∈Cweak):
    |(X.ellc*ᵥ kc) p-(EllC0*ᵥ kc0) p|≤CC0*(8*δ^2)+DC*(4*δ):=by
  have hRow:∑q:C×Fin 3,|X.ellc p q|≤CC0:=
    (actualOldPhysicalCoarseEllRowReceipt432 S step row v U Ubar W Q R p).trans
      (actualOldSameFourierRowMomentCap432 Ellc η Kcoarse A.ηpos A.ellCoarseNonneg A.ellCoarse (R/step.L) _)
  have hAbs:=actualOldContourAbsoluteSummable432 Ellc η Kcoarse A.ηpos A.ellCoarseNonneg A.ellCoarse
  have hW:=actualOldSameLevelContourWeakReceipt432 Ellc η Kcoarse A.ηpos A.ellCoarseNonneg A.ellCoarse Rc δ hδ
  have hd:=actualOldSameLevelWeakCutRow432 Ellc W (R/step.L) Rc hRc δ hδ hAbs
    (fun a b=>(hW a b).1) p.1.1 p.1.2 p.2 (fun z hz e he=>hCweak e (hPath z hz e he))
  have hD:∑q:C×Fin 3,|X.ellc p q-EllC0 p q|≤DC:=by
    simp only [Fintype.sum_prod_type,registeredOrdinaryInput,registeredOutEll,actualOldUncutFlatCoarseEll432]
    exact hd.trans (by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        _≤∑b:HistTwo,actualOldWeakSameCap432 η Kcoarse δ Rc:=Finset.sum_le_sum (fun b _=>(hW p.1.2 b).2)
        _=_:=by simp [Finset.sum_const,nsmul_eq_mul,actualOldWeakSameCap432,mul_assoc])
  exact actualOldPhysicalLinearRowDiff432 X.ellc EllC0 kc kc0 p CC0 DC (4*δ) (8*δ^2)
    (by positivity) (by positivity) hRow hD
    (fun q=>actualOldCenteredCoarseSineCurlGlobalBound432 cutC W Cweak δ hδ hCweak q.1 q.2)
    (fun q hq=>actualOldCoarseSineLinearCurlLocal432 cutC W Cweak δ hδ hCweak q.1 q.2 (hFace q hq))

end
end Step17Source.Occupied.Marked
