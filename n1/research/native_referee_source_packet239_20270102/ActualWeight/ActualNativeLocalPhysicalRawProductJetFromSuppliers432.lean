import ActualNativeLocalPhysicalRawProductField432
import ActualNativePhysicalBandProjectionStrongFieldBeforeL432
import ActualOldNativeLocalResidualLabelExtension432
import ActualNativePhysicalCompressionProductJet432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators ENNReal Matrix.Norms.L2Operator
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
variable {n m:ℕ}[NeZero n][NeZero m]
local notation "X" => (Link n×Fin 3→ℝ)
local notation "Y" => (Link m×Fin 3→ℝ)
local notation "Chart" => ActualOldNativeLocalPrimitiveChart432 n m
local notation "Read" => ActualOldNativeLocalPrimitiveRead432 n m
local notation "rX" => (actualOldNativeLocalColumnRead432 (m:=m))
local notation "rF" => (actualOldNativeLocalAlignedRead432 (m:=m))
local notation "rC" => (actualOldNativeLocalCoarseRead432 (n:=n))
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(z ζ:ℂ)
local notation "S" => actualOldNativeSmoothColorColumn432 L hL hn (fun _=>1) cutF rX a
local notation "P" => actualOldNativeBareInitialCutColorProjectionBank432 cutF (fun _=>1) rF 1 a
local notation "H" => actualOldNativeFirstSmoothBandProjection432 L hL (fun _=>1) cutC η K rC a
local notation "A" => actualOldNativeCompressionCorrector432 1 L (by decide) hL hn ζ (fun _=>1) cutF rX a

theorem actualNativeLocalPhysicalRawProductJetFromSuppliers432
    (pf:ActualNativePathField432 P X)(hf:ActualNativePathField432 H Y)
    (pE:ActualNativeCommonPathJetEnvelope432 P)(hE:ActualNativeCommonPathJetEnvelope432 H)
    (sE:ActualNativeCommonPathJetEnvelope432 S)(aE:ActualNativeCommonPathJetEnvelope432 A)
    (R RP RH:ℝ)(hRP:R≤RP)(hRH:R≤RH)
    (hp:ActualNativeCommonFieldJetBound432 P pf pE (Metric.ball (0:X) RP))
    (hh:ActualNativeCommonFieldJetBound432 H hf hE (Metric.ball (0:Y) RH))
    (hs:ActualNativeCommonFieldJetBound432 S (actualNativeLocalSmoothField432 L hL hn cutF a) sE (Metric.ball (0:Chart) R))
    (ha:ActualNativeCommonFieldJetBound432 A (actualNativeLocalCorrectorField432 L hL hn cutF a ζ) aE (Metric.ball (0:Chart) R)):
    ActualNativeCommonFieldJetBound432
      (actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC (fun _=>1) (fun _=>1) (fun _=>1) z ζ)
      (actualNativeLocalPhysicalRawProductField432 L hL hn cutF cutC η K a z ζ pf hf)
      (actualNativeCompressionProductEnvelope432 S P ActualCountableColorPath.one H A z ζ
        sE pE actualNativePathOneEnvelope432 hE aE) (Metric.ball (0:Chart) R):=by
  exact actualNativeCompressionProductFieldBound432 S P ActualCountableColorPath.one H A z ζ
    (actualNativeLocalSmoothField432 L hL hn cutF a)
    (actualNativePathFieldPullback432 P pf actualNativeLocalAlignedCLM432)
    actualNativeIdentityPathField432
    (actualNativePathFieldPullback432 H hf actualNativeLocalCoarseCLM432)
    (actualNativeLocalCorrectorField432 L hL hn cutF a ζ)
    sE pE actualNativePathOneEnvelope432 hE aE _ hs
    (hp.pullback actualNativeLocalAlignedCLM432 actualNativeLocalAlignedCLMNorm432 _
      (fun x hx=>Metric.ball_subset_ball hRP (actualNativeLocalAlignedBall432 R hx)))
    (actualNativeIdentityPathFieldBound432 _)
    (hh.pullback actualNativeLocalCoarseCLM432 actualNativeLocalCoarseCLMNorm432 _
      (fun x hx=>Metric.ball_subset_ball hRH (actualNativeLocalCoarseBall432 R hx))) ha

theorem actualNativeLocalPhysicalRawProductBandFieldAt432(pf:ActualNativePathField432 P X)
    (hP:∀v:X,actualNativePathFieldAt432 P pf v=
      actualOldNativeBareInitialCutColorProjectionBank432 cutF (fun e=>actualFrameExpGroup (fun c=>v (e,c))) rF 1 a)
    (v:Chart):
    let F:=actualOldNativeOccupiedSpinFourier432 L hL .smooth
    let hf:=actualNativePhysicalBandProjectionField432 F cutC η K rC L a
    actualNativePathFieldAt432 _ (actualNativeLocalPhysicalRawProductField432 L hL hn cutF cutC η K a z ζ pf hf) v=
      actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC
        (actualOldNativeLocalPrimitiveExp432 v).Vcolumn (actualOldNativeLocalPrimitiveExp432 v).Vf
        (actualOldNativeLocalPrimitiveExp432 v).Ustar z ζ:=by
  intro F hf
  exact actualNativeLocalPhysicalRawProductFieldAt432 L hL hn cutF cutC η K a z ζ pf hf hP
    (fun x=>actualNativePhysicalBandProjectionFieldAt432 F cutC η K rC L a x) v
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeLocalPhysicalRawProductJetFromSuppliers432
#print axioms Step17Source.Occupied.Marked.actualNativeLocalPhysicalRawProductBandFieldAt432
