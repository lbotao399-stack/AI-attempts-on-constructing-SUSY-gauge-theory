import ActualNativeLocalRawProductBeforePeriodSupplier432
import ActualNativeResidualRawMaskFromPhysicalField432
import ActualOldNativePhysicalGroupedResidualField432
import ActualOldNativeDirectFrameJetCap432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaParent851 XuGap.ActualNativeFaceSelectorBall851
open scoped Matrix BigOperators ENNReal Matrix.Norms.L2Operator
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2500000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
variable {n m:ℕ}[NeZero n][NeZero m]
variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(z ζ:ℂ)
local notation "Chart" => ActualOldNativeLocalPrimitiveChart432 n m
local notation "rX" => (actualOldNativeLocalColumnRead432 (m:=m))
local notation "rF" => (actualOldNativeLocalAlignedRead432 (m:=m))
local notation "rC" => (actualOldNativeLocalCoarseRead432 (n:=n))
local notation "A" => actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC (fun _=>1) (fun _=>1) (fun _=>1) z ζ
local notation "u" => actualNativePhysicalLocalRawProductReach432 L hL hn cutF cutC η K a (fun _=>1) (fun _=>1) (fun _=>1) z ζ
local notation "F" => actualOldNativeCompressionRawFlatFromShape432
  (actualOldNativeFirstPhysicalProductShape432 L hL hn cutF cutC η K a rX rF rC
  (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) z 0 ζ ζ)

/-- On every actual local chart, the original raw field's immutable
lift-length mask follows directly from the physical field evaluation,
not from an assumption about the off-support field. -/
theorem actualNativeLocalPhysicalRawMaskedField432(R:ℝ)(ha:0<a)
    (f:ActualNativePathField432 A Chart)(P:ActualNativeCommonPathJetEnvelope432 A)
    (hf:∀v:Chart,actualNativePathFieldAt432 A f v=
      actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC
      (actualOldNativeLocalPrimitiveExp432 v).Vcolumn (actualOldNativeLocalPrimitiveExp432 v).Vf
      (actualOldNativeLocalPrimitiveExp432 v).Ustar z ζ)
    (hJ:ActualNativeCommonFieldJetBound432 A f P (Metric.ball (0:Chart) R)):
    ActualNativeCommonFieldJetBound432 A f (actualNativeStructuralMaskedEnvelope432 A P
      (fun i j p=>(canonicalRoute ((A).lift i j p)).length≤(u).len i j p)) (Metric.ball (0:Chart) R):=by
  apply actualNativeRawPhysicalMaskedFieldBound432 A f P _ hJ (u).len a ha (u).weight
  intro v
  rw [hf v]
  exact actualNativePhysicalLocalRawProductWeightDom432 L hL hn cutF cutC η K a
    (actualOldNativeLocalPrimitiveExp432 v).Vcolumn (actualOldNativeLocalPrimitiveExp432 v).Vf
    (actualOldNativeLocalPrimitiveExp432 v).Ustar z ζ ha.le

/-- Actual positive common residual envelope on the same raw and
compensating label, using the literal first-column chart projection. -/
theorem actualNativeLocalPhysicalResidualMaskedField432(R B C:ℝ)(ha:0<a)(hB:0<B)(hC:0<C)
    (hFrame:∀(v w:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖w‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • w) else star (actualFrameExp (v+t • w))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • w) else star (actualFrameExp (v+t • w))) 0‖≤C)
    (f:ActualNativePathField432 A Chart)(P:ActualNativeCommonPathJetEnvelope432 A)
    (hf:∀v:Chart,actualNativePathFieldAt432 A f v=
      actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC
      (actualOldNativeLocalPrimitiveExp432 v).Vcolumn (actualOldNativeLocalPrimitiveExp432 v).Vf
      (actualOldNativeLocalPrimitiveExp432 v).Ustar z ζ)
    (hJ:ActualNativeCommonFieldJetBound432 A f P (Metric.ball (0:Chart) R)):
    let Q:=actualNativeStructuralMaskedEnvelope432 A P
      (fun i j p=>(canonicalRoute ((A).lift i j p)).length≤(u).len i j p)
    ActualNativeCommonFieldJetBound432 (actualOldNativeCompressionGroupedResidual432 F L hL hn (fun _=>1) rX a)
      (actualOldNativeGroupedResidualField432 F L hL hn (fun _=>1) rX a f actualNativeLocalColumnCLM432)
      (actualOldNativeGroupedResidualEnvelope432 F L hL hn (fun _=>1) rX a Q (4*(B+C+B^2)) (by positivity))
      (Metric.ball (0:Chart) R):=by
  intro Q
  exact actualOldNativeGroupedResidualFieldBound432 F L hL hn (fun _=>1) rX a R B C hB hC hFrame
    f Q _ actualNativeLocalColumnCLM432 actualNativeLocalColumnCLMNorm432
    (actualNativeLocalColumnBall432 R)
    (actualNativeLocalPhysicalRawMaskedField432 L hL hn cutF cutC η K a z ζ R ha f P hf hJ)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeLocalPhysicalRawMaskedField432
#print axioms Step17Source.Occupied.Marked.actualNativeLocalPhysicalResidualMaskedField432
