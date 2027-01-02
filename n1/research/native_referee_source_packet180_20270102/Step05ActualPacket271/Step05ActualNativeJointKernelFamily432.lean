import Step05ActualNativeGaugeJointFamily432
import Step05ActualNativeJointCrossWindowInversePrice432

/-! Exact original expanding joint physical kernel family and
its finite inverse at the same actual centered cell labels. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators
def rawTopNativeJointExpandEntry432(step:ActualOrdinaryHistoryStep)
    (A:∀n:ℕ,Matrix (RawTopNativeJointExpand432 step n) (RawTopNativeJointExpand432 step n) ℝ)
    (x y:LiftVector)(r s:RawTopBlochSlot432 step.L)(c d:Fin 3)(n:ℕ):ℝ:=
  A n (rawTopNativeJointExpandSlot432 step n x r c) (rawTopNativeJointExpandSlot432 step n y s d)
def rawTopNativeJointInverseFamilyCaps432(step:ActualOrdinaryHistoryStep)
    (A U:∀n:ℕ,Matrix (RawTopNativeJointExpand432 step n) (RawTopNativeJointExpand432 step n) ℝ)
    (ρ σ K KQ:ℝ):Prop:=
    ∀n:ℕ,let N:=rawTopNativeExpandFine432 step n;let M:=rawTopNativeExpandCoarse432 n
      letI:NeZero N.val:=⟨N.ne_zero⟩
      letI:NeZero M.val:=⟨M.ne_zero⟩
      letI:DecidableEq (RawTopNativeJointExpand432 step n):=Classical.decEq _
      letI:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
      U n*A n=1 ∧ A n*U n=1 ∧
      rawTopNativeRectCap432 (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L)
        (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L) ρ (U n) K∧
      rawTopNativeRectCap432 (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L)
        (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L) σ (A n) KQ
end Step17Source.Occupied.Marked
