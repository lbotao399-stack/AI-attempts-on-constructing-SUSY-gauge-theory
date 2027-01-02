import ActualNativeObservedFieldValueBudget432
import ActualNativeLocalPhysicalResidualMaskedField432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualReplicaParent851 XuGap.ActualNativeFaceSelectorBall851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeSignedPathStokes948
open scoped Matrix BigOperators ENNReal Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
variable {n m:ℕ}[NeZero n][NeZero m]
local notation "Chart" => ActualOldNativeLocalPrimitiveChart432 n m
local notation "rX" => (actualOldNativeLocalColumnRead432 (m:=m))
local notation "rF" => (actualOldNativeLocalAlignedRead432 (m:=m))
local notation "rC" => (actualOldNativeLocalCoarseRead432 (n:=n))

theorem actualNativeLocalPrimitiveExpZeroFields432:
    (actualOldNativeLocalPrimitiveExp432 (0:Chart)).Vcolumn=(fun _=>1)∧
    (actualOldNativeLocalPrimitiveExp432 (0:Chart)).Vf=(fun _=>1)∧
    (actualOldNativeLocalPrimitiveExp432 (0:Chart)).Ustar=(fun _=>1):=by
  have h0:actualFrameExpGroup (0:Fin 3→ℝ)=1:=by
    have h:=actualFrameExpDisplacement (0:Fin 3→ℝ)
    simp only [Pi.zero_apply,abs_zero,Finset.sum_const_zero] at h
    have hz:actualFrameExp (0:Fin 3→ℝ)=1:=sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
    apply XuGap.ActualSU2HaarU01.mat_injective
    change fundamental (actualFrameExpGroup (0:Fin 3→ℝ))=fundamental (1:SU2)
    rw [actualFrameExpGroupMatrix,hz,fund_one]
  refine ⟨?_,?_,?_⟩ <;> funext e <;> exact h0

variable (L:ℕ)(hL:0<L)(hn:n=L*m)(cutF:NativeSite n)(cutC:NativeSite m)(η K a:ℝ)(ζ:ℂ)
local notation "A0" => actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC (fun _=>1) (fun _=>1) (fun _=>1) 0 ζ
local notation "u0" => actualNativePhysicalLocalRawProductReach432 L hL hn cutF cutC η K a (fun _=>1) (fun _=>1) (fun _=>1) 0 ζ

/-- Actual reference coefficient of the real physical raw field.
The zero source field and zero wave have not been independently fitted.
The reserve is the same raw supplier's strengthened value component. -/
theorem actualNativeLocalFlatReferenceValueBudget432(R ν:ℝ)(hR:0<R)
    (f:ActualNativePathField432 A0 Chart)(P:ActualNativeCommonPathJetEnvelope432 A0)
    (hf:∀v:Chart,actualNativePathFieldAt432 A0 f v=
      actualOldNativeFirstPhysicalProduct432 L hL hn cutF cutC η K a rX rF rC
      (actualOldNativeLocalPrimitiveExp432 v).Vcolumn (actualOldNativeLocalPrimitiveExp432 v).Vf
      (actualOldNativeLocalPrimitiveExp432 v).Ustar 0 ζ)
    (hJ:ActualNativeCommonFieldJetBound432 A0 f P (Metric.ball (0:Chart) R))
    (b:ActualNativeJetTriple432)(hb:ActualNativePhysicalStrongJetBudget432 u0 P ν b):
    ActualNativePathBudget432 (actualNativePathEnvelopePriceBank432
      (actualNativeStrengthenedWeight432 A0 (fun i j p=>((u0).len i j p:ℝ)) ν)
      (fun i j p c d=>‖(A0).coeff i j p c d‖)) b.1:=by
  have hZ:=actualNativeLocalPrimitiveExpZeroFields432 (n:=n) (m:=m)
  have hRef:actualNativePathFieldAt432 A0 f (0:Chart)=A0:=by
    rw [hf 0,hZ.1,hZ.2.1,hZ.2.2]
  exact actualNativeObservedFieldValueBudget432 A0 f P _ hJ (0:Chart)
    (Metric.mem_ball_self hR) hRef _ ν b hb
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeLocalPrimitiveExpZeroFields432
#print axioms Step17Source.Occupied.Marked.actualNativeLocalFlatReferenceValueBudget432
