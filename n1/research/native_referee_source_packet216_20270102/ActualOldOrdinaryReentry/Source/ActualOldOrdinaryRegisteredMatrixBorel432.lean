import ActualOldRegisteredOrdinaryInputCoreUnified432
import ActualOldNativePhysicalPrimitiveContinuous432
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
  ActualNativeCurvatureChord851 ActualNativeSignedRootedPredictor851
  ActualNativeCanonicalLiftPath851 ActualPhysicalFlatSymbolEntry851
  ActualSixPhysicalRows851 ActualGeneratedSeedGeometry851
open MeasureTheory
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {n m:ℕ}[NeZero n][NeZero m]

theorem actualOldOrdinaryGaugeTransportBorel432(x:Site n)(p:List Step)(a b:Fin 3):
    Measurable (fun U:Config n=>gaugeTransportEntry U x p a b):=
  (actualOldNativeAdjColorContinuous432 a b).measurable.comp (actualOldNativeSignedTransportMeasurable432 x p)

theorem actualOldOrdinaryPrescribedGaugeCoeffBorel432 {A B:Type}
    (F:FlatSymbol A B)(z:LiftVector)(R:ℕ)(x:Site n)(p:List Step)
    (a:A)(b:B)(ca cb:Fin 3):
    Measurable (fun U:Config n=>actualPrescribedGaugePathCoefficient F z U R x p a b ca cb):=by
  classical
  by_cases h:p.length≤R
  · simp only [actualPrescribedGaugePathCoefficient,if_pos h]
    exact measurable_const.mul (actualOldOrdinaryGaugeTransportBorel432 x p ca cb)
  · simp [actualPrescribedGaugePathCoefficient,h,measurable_const]

theorem actualOldOrdinaryCanonicalGaugeCoeffBorel432 {A B:Type}
    (F:FlatSymbol A B)(R:ℕ)(x y:Site n)(a:A)(b:B)(ca cb:Fin 3):
    Measurable (fun U:Config n=>actualCanonicalGaugeCoefficient F U R x y a b ca cb):=by
  classical
  unfold actualCanonicalGaugeCoefficient
  apply Finset.measurable_fun_sum _
  intro u _
  dsimp only
  by_cases h:(canonicalRoute (boundedLiftVector R u)).length≤R ∧
      endSigned x (canonicalRoute (boundedLiftVector R u))=y
  · simp only [h,if_true]
    exact measurable_const.mul (actualOldOrdinaryGaugeTransportBorel432 x _ ca cb)
  · simp only [h,if_false]
    exact measurable_const

theorem actualOldRegisteredOrdinaryMfBorel432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(R:ℕ)(x:Site n)(y:Site m)
    (a b:HistDoubledTwo)(ca cb:Fin 3):
    Measurable (fun Ubar:Config n=>registeredOrdinaryMf S step c Ubar R x y a b ca cb):=by
  classical
  unfold registeredOrdinaryMf
  apply Finset.measurable_fun_sum _
  intro u _
  dsimp only
  by_cases h:registeredCellHit (nativeCenteredParent step.L x) (boundedLiftVector R u) y
  · simp only [h,if_true]
    unfold actualOrdinaryMfPhysicalPath
    exact actualOldOrdinaryPrescribedGaugeCoeffBorel432 _ _ _ _ _ _ _ _ _
  · simp only [h,if_false]
    exact measurable_const

theorem actualOldRegisteredOutEllBorel432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(R:ℕ)(a b:RegisteredFace m×Fin 3):
    Measurable (fun V:Config m=>registeredOutEll S step c V R a b):=
  actualOldOrdinaryCanonicalGaugeCoeffBorel432 _ _ _ _ _ _ _ _

theorem actualOldRegisteredMnBorel432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(R:ℕ)(a:BC (RegisteredBond m))(b:CC (RegisteredFace m)):
    Measurable (fun V:Config m=>registeredMn S step c V R a b):=
  actualOldOrdinaryCanonicalGaugeCoeffBorel432 _ _ _ _ _ _ _ _

theorem actualOldRegisteredNBorel432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (c:ActualOrdinaryRowConstants)(R:ℕ)(a:RegisteredComplement m)(b:CC (RegisteredFace m)):
    Measurable (fun V:Config m=>registeredN S step c V R a b):=
  actualOldOrdinaryCanonicalGaugeCoeffBorel432 _ _ _ _ _ _ _ _
#print axioms actualOldOrdinaryCanonicalGaugeCoeffBorel432
#print axioms actualOldRegisteredOrdinaryMfBorel432
#print axioms actualOldRegisteredOutEllBorel432
#print axioms actualOldRegisteredMnBorel432
#print axioms actualOldRegisteredNBorel432
end
end Step17Source.Occupied.HardTwo
