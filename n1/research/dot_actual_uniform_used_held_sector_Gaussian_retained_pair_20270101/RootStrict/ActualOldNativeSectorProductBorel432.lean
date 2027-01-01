import ActualOldNativeCanonicalHeldPredictorBorel432
import ActualOldNativeSectorPartition432

/-! Original p114 sector profile factors are Borel functions of the
same actual physical fine field and raw predictor. The actual used
held chart supplies these without new random variables. The finite
partition remains pointwise, not independence of its factors. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualFrameRowMinimizer851
open scoped BigOperators
open MeasureTheory
variable {Z:Type}[MeasurableSpace Z]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(U:Z→Config N.val)(Ubar:Config N.val)(W:Config M.val)(Q:Z→Config M.val)(cut:ℕ)
variable (χ:ℝ→ℝ)(aF aN:ℝ)
variable (Sf:Finset (RegisteredFace N.val))(Sn:Finset (RegisteredBond M.val))
local notation "X" => fun x:Z=>registeredOrdinaryInput S step row v (U x) Ubar W (Q x) cut

theorem actualOldNativeFineGroupBorel432(hU:Measurable U)(p:RegisteredFace N.val):
    Measurable (fun x:Z=>(X x).fineGroup p):=by
  change Measurable (fun x:Z=>plaquetteGroup (U x) p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1))
  unfold plaquetteGroup
  have hr:∀e:Link N.val,Measurable (fun x:Z=>U x e):=fun e=>(measurable_pi_apply e).comp hU
  exact (((hr _).mul (hr _)).mul ((hr _).inv)).mul ((hr _).inv)

theorem actualOldNativeNoiseGroupBorel432(hQ:Measurable Q)(p:RegisteredBond M.val):
    Measurable (fun x:Z=>(X x).noiseGroup p):=by
  change Measurable (fun x:Z=>W p*(Q x p)⁻¹)
  exact measurable_const.mul (((measurable_pi_apply p).comp hQ).inv)

theorem actualOldNativeOriginalSectorProductBorel432
    (hU:Measurable U)(hQ:Measurable Q)(hχ:Measurable χ):
    Measurable (fun x:Z=>actualOldNativeOriginalSectorProduct432 S step row v
      (U x) Ubar W (Q x) cut Sf Sn χ aF aN):=by
  classical
  unfold actualOldNativeOriginalSectorProduct432
  apply Measurable.mul
  · apply Finset.measurable_prod
    intro p _
    unfold actualOldNativeFineSectorFactor432
    have h:=hχ.comp (((actualOldCompactChordContinuous432.measurable.comp
      (actualOldNativeFineGroupBorel432 S step row v U Ubar W Q cut hU p)).div_const aF).pow_const 2)
    split
    · exact measurable_const.sub h
    · exact h
  · apply Finset.measurable_prod
    intro p _
    unfold actualOldNativeNoiseSectorFactor432
    have h:=hχ.comp (((actualOldCompactChordContinuous432.measurable.comp
      (actualOldNativeNoiseGroupBorel432 S step row v U Ubar W Q cut hQ p)).div_const aN).pow_const 2)
    split
    · exact measurable_const.sub h
    · exact h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalSectorProductBorel432
