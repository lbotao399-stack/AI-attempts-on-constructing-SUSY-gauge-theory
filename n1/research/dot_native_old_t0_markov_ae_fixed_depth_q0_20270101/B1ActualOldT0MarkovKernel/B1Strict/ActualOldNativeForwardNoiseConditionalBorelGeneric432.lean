import ActualOldNativeForwardNoiseConditionalGeneric432
import ActualOldNativeChordContinuousCore432
import Mathlib.Analysis.CStarAlgebra.Classes
/-! Actual original conditional forward density Borel receiver.
Measurability of the same original physical shared tag weights and
same actual predictor is the only read premise; no independent law. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairReferenceMeasurable851
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)
variable (hδQ:G.δQ≤1)(β κ:ℝ)
theorem actualOldNativeForwardNoiseConditionalBorel432
    (hTag:∀a:Site m→TagA,∀b:Link m→TagB,Measurable (fun U:Config n=>actualOldNativeRawJointTagWeight432 G U a b))
    (hQ:∀a:Site m→TagA,∀b:Link m→TagB,Measurable (fun U:Config n=>rawPredictor432 G U a b hδQ)):
    Measurable (fun UV:Config n×Config m=>actualOldNativeForwardNoiseConditionalDensity432 G hδQ β κ UV.1 UV.2):=by
  classical
  unfold actualOldNativeForwardNoiseConditionalDensity432
  apply Finset.measurable_sum
  intro a _
  apply Finset.measurable_sum
  intro b _
  apply Measurable.mul
  · exact (hTag a b).comp measurable_fst
  · apply Finset.measurable_prod
    intro e _
    have hq:Measurable (fun UV:Config n×Config m=>rawPredictor432 G UV.1 a b hδQ e):=
      (measurable_pi_apply e).comp ((hQ a b).comp measurable_fst)
    have hu:Measurable (fun UV:Config n×Config m=>UV.2 e):=
      (measurable_pi_apply e).comp measurable_snd
    have hChord:=chordContinuous.measurable.comp (hu.mul hq.inv)
    unfold actualOldNativeNoiseKernelDensity432 actualOldNativeNoiseKernelBare432
    exact measurable_const.mul (Real.continuous_exp.measurable.comp
      ((measurable_const.mul (hChord.pow_const 2)).div_const 2))

theorem actualOldNativeForwardNoiseConditionalProbability432(U:Config n)
    (hTag:∑a:Site m→TagA,∑b:Link m→TagB,actualOldNativeRawJointTagWeight432 G U a b=1):
    IsProbabilityMeasure ((linkMeasure m).withDensity (fun V=>ENNReal.ofReal
      (actualOldNativeForwardNoiseConditionalDensity432 G hδQ β κ U V))) :=by
  let K:=actualOldNativeForwardNoiseConditionalDensity432 G hδQ β κ U
  have h:=actualOldNativeForwardNoiseConditionalUnit432 G hδQ β κ U hTag
  have hn:∀V,0≤K V:=actualOldNativeForwardNoiseConditionalNonneg432 G hδQ β κ U
  constructor
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal h.1 (Filter.Eventually.of_forall hn),h.2]
  simp
end
end XuGap.ActualOldReverseRawTaggedPredictor432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeForwardNoiseConditionalBorel432
#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.actualOldNativeForwardNoiseConditionalProbability432
