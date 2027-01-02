import ActualNativeLocalPrimitivePhysicalFieldsOnly432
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

/-- The actual original raw product made into a common three-coordinate
field. P0 and H are exactly their original countable banks; their
specific grouped field suppliers are retained as inputs here. Column
and corrector are tied to the same physical raw repair chart. -/
def actualNativeLocalPhysicalRawProductField432
    (pf:ActualNativePathField432 P X)(hf:ActualNativePathField432 H Y):
    ActualNativePathField432 (actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC
      (fun _=>1) (fun _=>1) (fun _=>1) z ζ) Chart:=
  actualNativeCompressionProductField432 S P ActualCountableColorPath.one H A z ζ
    (actualNativeLocalSmoothField432 L hL hn cutF a)
    (actualNativePathFieldPullback432 P pf actualNativeLocalAlignedCLM432)
    actualNativeIdentityPathField432
    (actualNativePathFieldPullback432 H hf actualNativeLocalCoarseCLM432)
    (actualNativeLocalCorrectorField432 L hL hn cutF a ζ)

theorem actualNativeLocalPhysicalRawProductFieldAt432(pf:ActualNativePathField432 P X)(hf:ActualNativePathField432 H Y)
    (hP:∀v:X,actualNativePathFieldAt432 P pf v=
      actualOldNativeBareInitialCutColorProjectionBank432 cutF (fun e=>actualFrameExpGroup (fun c=>v (e,c))) rF 1 a)
    (hH:∀v:Y,actualNativePathFieldAt432 H hf v=
      actualOldNativeFirstSmoothBandProjection432 L hL (fun e=>actualFrameExpGroup (fun c=>v (e,c))) cutC η K rC a)
    (v:Chart):
    actualNativePathFieldAt432 _ (actualNativeLocalPhysicalRawProductField432 L hL hn cutF cutC η K a z ζ pf hf) v=
      actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC
        (actualOldNativeLocalPrimitiveExp432 v).Vcolumn (actualOldNativeLocalPrimitiveExp432 v).Vf
        (actualOldNativeLocalPrimitiveExp432 v).Ustar z ζ:=by
  unfold actualNativeLocalPhysicalRawProductField432 actualOldNativeFirstPhysicalProduct432
  rw [actualNativeCompressionProductFieldAt432,actualNativeLocalSmoothFieldAt432,
    actualNativeIdentityPathFieldAt432,actualNativeLocalCorrectorFieldAt432]
  have hP':actualNativePathFieldAt432 P (actualNativePathFieldPullback432 P pf actualNativeLocalAlignedCLM432) v=
      actualOldNativeBareInitialCutColorProjectionBank432 cutF (actualOldNativeLocalPrimitiveExp432 v).Vf rF 1 a:=hP v.2.1
  have hH':actualNativePathFieldAt432 H (actualNativePathFieldPullback432 H hf actualNativeLocalCoarseCLM432) v=
      actualOldNativeFirstSmoothBandProjection432 L hL (actualOldNativeLocalPrimitiveExp432 v).Ustar cutC η K rC a:=hH v.2.2
  rw [hP',hH']

theorem actualNativeLocalPhysicalRawProductJet432(pf:ActualNativePathField432 P X)(hf:ActualNativePathField432 H Y)
    (pE:ActualNativeCommonPathJetEnvelope432 P)(hE:ActualNativeCommonPathJetEnvelope432 H)
    (R B C:ℝ)(hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (hp:ActualNativeCommonFieldJetBound432 P pf pE (Metric.ball (0:X) R))
    (hh:ActualNativeCommonFieldJetBound432 H hf hE (Metric.ball (0:Y) R)):
    let sE:=actualNativeFlatScalarWordJetEnvelope432 S (4*(B+C+B^2)) (by positivity)
      (fun _ _ p=>(actualOldNativeSmoothPathRoute432 L p).length)
    let aE:=actualNativeFlatScalarWordJetEnvelope432 A (4*(B+C+B^2)) (by positivity)
      (fun i j p=>(canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)).length)
    ActualNativeCommonFieldJetBound432
      (actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC (fun _=>1) (fun _=>1) (fun _=>1) z ζ)
      (actualNativeLocalPhysicalRawProductField432 L hL hn cutF cutC η K a z ζ pf hf)
      (actualNativeCompressionProductEnvelope432 S P ActualCountableColorPath.one H A z ζ
        sE pE actualNativePathOneEnvelope432 hE aE) (Metric.ball (0:Chart) R):=by
  intro sE aE
  exact actualNativeCompressionProductFieldBound432 S P ActualCountableColorPath.one H A z ζ
    (actualNativeLocalSmoothField432 L hL hn cutF a)
    (actualNativePathFieldPullback432 P pf actualNativeLocalAlignedCLM432)
    actualNativeIdentityPathField432
    (actualNativePathFieldPullback432 H hf actualNativeLocalCoarseCLM432)
    (actualNativeLocalCorrectorField432 L hL hn cutF a ζ)
    sE pE actualNativePathOneEnvelope432 hE aE _
    (actualNativeLocalSmoothJet432 L hL hn cutF a R B C hB hC hFrame)
    (hp.pullback actualNativeLocalAlignedCLM432 actualNativeLocalAlignedCLMNorm432 _ (actualNativeLocalAlignedBall432 R))
    (actualNativeIdentityPathFieldBound432 _)
    (hh.pullback actualNativeLocalCoarseCLM432 actualNativeLocalCoarseCLMNorm432 _ (actualNativeLocalCoarseBall432 R))
    (actualNativeLocalCorrectorJet432 L hL hn cutF a ζ R B C hB hC hFrame)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeLocalPhysicalRawProductFieldAt432
#print axioms Step17Source.Occupied.Marked.actualNativeLocalPhysicalRawProductJet432
