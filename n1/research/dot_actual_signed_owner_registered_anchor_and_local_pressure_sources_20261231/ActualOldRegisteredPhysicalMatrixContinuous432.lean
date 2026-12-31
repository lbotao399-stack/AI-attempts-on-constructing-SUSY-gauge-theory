import ActualOldReverseRawPredictorBondMeasurable432
import ActualPhysicalRowMatrixRegistration432

/-! Actual registered ordinary physical matrix entries are
continuous in their own physical raw/copied/output group
field. Genuine real Fourier coefficients, true finite
lifted integer labels and path/endpoint cut are fixed.
No proof of numerical row bounds is inferred. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
  ActualNativeCurvatureChord851 ActualNativeSignedRootedPredictor851
  ActualNativeCanonicalLiftPath851 ActualPhysicalFlatSymbolEntry851
  ActualOldReverseRawTaggedPredictor432 ActualSixPhysicalRows851
open scoped BigOperators Matrix
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

theorem actualOldPhysicalAdjColorContinuous432(a b:Fin 3):
    Continuous (fun u:SU2=>adjColor u a b):=by
  unfold adjColor fundamental ActualSU2HaarU01.mat
  fun_prop

theorem actualOldPhysicalCurvatureContinuous432(a:Fin 3):
    Continuous (fun u:SU2=>curvature u a):=by
  unfold curvature colorCoeff fundamental ActualSU2HaarU01.mat
  fun_prop

theorem actualOldGaugeTransportContinuous432(x:Site n)(p:List Step)(a b:Fin 3):
    Continuous (fun U:Config n=>gaugeTransportEntry U x p a b):=
  (actualOldPhysicalAdjColorContinuous432 a b).comp (rawSignedTransportContinuous432 x p)

theorem actualOldPrescribedGaugeCoeffContinuous432 {A B:Type*}
    (F:FlatSymbol A B)(z:LiftVector)(R:ℕ)(x:Site n)(p:List Step)
    (a:A)(b:B)(ca cb:Fin 3):
    Continuous (fun U:Config n=>actualPrescribedGaugePathCoefficient F z U R x p a b ca cb):=by
  classical
  by_cases h:p.length≤R
  · simpa [actualPrescribedGaugePathCoefficient,h] using
      continuous_const.mul (actualOldGaugeTransportContinuous432 x p ca cb)
  · simpa [actualPrescribedGaugePathCoefficient,h] using
      (continuous_const (α:=Config n) (b:=(0:ℝ)))

theorem actualOldCanonicalGaugeCoeffContinuous432 {A B:Type*}
    (F:FlatSymbol A B)(R:ℕ)(x y:Site n)(a:A)(b:B)(ca cb:Fin 3):
    Continuous (fun U:Config n=>actualCanonicalGaugeCoefficient F U R x y a b ca cb):=by
  classical
  unfold actualCanonicalGaugeCoefficient
  apply continuous_finsetSum
  intro u _
  dsimp only
  by_cases h:(canonicalRoute (boundedLiftVector R u)).length≤R ∧
      endSigned x (canonicalRoute (boundedLiftVector R u))=y
  · simp only [h,if_true]
    exact continuous_const.mul (actualOldGaugeTransportContinuous432 x _ ca cb)
  · simp only [h,if_false]
    exact continuous_const

theorem actualOldRegisteredOrdinaryMfContinuous432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(R:ℕ)(x:Site n)(y:Site m)
    (a b:HistDoubledTwo)(ca cb:Fin 3):
    Continuous (fun Ubar:Config n=>registeredOrdinaryMf S step c Ubar R x y a b ca cb):=by
  classical
  unfold registeredOrdinaryMf
  apply continuous_finsetSum
  intro u _
  dsimp only
  by_cases h:registeredCellHit (nativeCenteredParent step.L x) (boundedLiftVector R u) y
  · simp only [h,if_true]
    unfold actualOrdinaryMfPhysicalPath
    exact actualOldPrescribedGaugeCoeffContinuous432 _ _ _ _ _ _ _ _ _
  · simp only [h,if_false]
    exact continuous_const

theorem actualOldRegisteredOutEllContinuous432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(R:ℕ)(a b:RegisteredFace m×Fin 3):
    Continuous (fun V:Config m=>registeredOutEll S step c V R a b):=
  actualOldCanonicalGaugeCoeffContinuous432 _ _ _ _ _ _ _ _

theorem actualOldRegisteredMnContinuous432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(R:ℕ)(a:BC (RegisteredBond m))(b:CC (RegisteredFace m)):
    Continuous (fun V:Config m=>registeredMn S step c V R a b):=
  actualOldCanonicalGaugeCoeffContinuous432 _ _ _ _ _ _ _ _

theorem actualOldRegisteredNContinuous432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(R:ℕ)(a:RegisteredComplement m)(b:CC (RegisteredFace m)):
    Continuous (fun V:Config m=>registeredN S step c V R a b):=
  actualOldCanonicalGaugeCoeffContinuous432 _ _ _ _ _ _ _ _

end
end Step17Source.Occupied.HardTwo
