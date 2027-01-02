import Step05ActualNativeA0PhysicalRootKernel432
import Step05ActualNativeRealTsumFiniteAction432

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeSignedPathStokes948 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance a0ApplyN:NeZero N.val:=⟨N.ne_zero⟩
local instance a0ApplyM:NeZero M.val:=⟨M.ne_zero⟩
local instance a0ApplyMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Y" => RawTopOriginalJointTangent432 N M
local notation "Z" => Link M.val×Fin 3

set_option maxHeartbeats 1600000 in
theorem rawTopNativeA0PhysicalMatrixActionPointwise432(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hAbs:∀r:HistAlias step.L,∀i j:Fin 4,Summable (fun z:LiftVector=>
      |actualA0LiteralCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step r i j z|))
    (B:RawTopPhysicalPotential432 M.val)(p:Y):
    (∑q:Z,(rawTopNativeA0PhysicalRootMatrix432 (N:=N) (M:=M) steps step) p q*B q.1 q.2)=
      rawTopOriginalNativeStationaryTangent432 N M steps step B p:=by
  classical
  let f:=fun z:LiftVector=>fun q:Z=>rawTopNativeA0PhysicalRootLeaf432 steps step z p q
  let b:=fun q:Z=>B q.1 q.2
  have hs(q:Z):Summable (fun z=>f z q*b q):=by
    have ha:Summable (fun z:LiftVector=>|f z q|):=
      rawTopNativeA0PhysicalRootLeafAbsolute432 steps step hAbs p q
    have hn:Summable (fun z:LiftVector=>‖f z q‖):=by simpa only [Real.norm_eq_abs] using ha
    exact hn.of_norm.mul_right (b q)
  calc
    _=∑q:Z,(∑'z:LiftVector,f z q)*b q:=rfl
    _=∑'z:LiftVector,∑q:Z,f z q*b q:=rawTopNativeRealTsumFiniteAction432 f b hs
    _=rawTopOriginalNativeStationaryTangent432 N M steps step B p:=by
      cases p with
      | inl q=>
        rcases q with ⟨e,c⟩
        rw [rawTopOriginalNativeStationaryTangent432,rawTopOriginalNativeStationaryA0432]
        refine congrArg (fun g:LiftVector→ℝ=>∑'z,g z) ?_
        funext z
        exact rawTopNativeA0PhysicalRootLeafRead432 steps step B (.inl (e,c)) z
      | inr q=>
        have h0:(fun z:LiftVector=>∑j:Z,f z j*b j)=fun _=>0:=by
          funext z
          exact rawTopNativeA0PhysicalRootLeafRead432 steps step B (.inr q) z
        rw [h0,tsum_zero,rawTopOriginalNativeStationaryTangent432]

theorem rawTopNativeA0PhysicalMatrixAction432(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hAbs:∀r:HistAlias step.L,∀i j:Fin 4,Summable (fun z:LiftVector=>
      |actualA0LiteralCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step r i j z|))
    (B:RawTopPhysicalPotential432 M.val):
    ((rawTopNativeA0PhysicalRootMatrix432 (N:=N) (M:=M) steps step : Matrix Y Z ℝ)*ᵥ(fun q:Z=>B q.1 q.2))=
      rawTopOriginalNativeStationaryTangent432 N M steps step B:=by
  classical
  funext p
  exact rawTopNativeA0PhysicalMatrixActionPointwise432 steps step hAbs B p

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeA0PhysicalMatrixActionPointwise432
#print axioms Step17Source.Occupied.Marked.rawTopNativeA0PhysicalMatrixAction432
