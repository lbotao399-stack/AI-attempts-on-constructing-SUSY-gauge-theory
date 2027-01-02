import Step05ActualNativeGaugeJointCrossWindow432
import Step05ActualNativeJointPhysicalFixedPoint432
import Step05ActualNativeGaugePhysicalFixedPoint432

/-! Actual expanding fine/coarse periods and full physical cell
indices. Family evaluation retains original gauge residues and joint
fine-or-frame slot. No infinite kernel is defined by these finite reads. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualGeneratedSeedGeometry851
open scoped Matrix BigOperators
def rawTopNativeExpandCoarse432(n:ℕ):ℕ+:=⟨n+1,Nat.succ_pos n⟩
def rawTopNativeExpandFine432(step:ActualOrdinaryHistoryStep)(n:ℕ):ℕ+:=⟨step.L*(n+1),Nat.mul_pos step.hL (Nat.succ_pos n)⟩
abbrev RawTopNativeGaugeExpand432(step:ActualOrdinaryHistoryStep)(n:ℕ):=RawTopOriginalGaugeSite432 (rawTopNativeExpandFine432 step n)
abbrev RawTopNativeJointExpand432(step:ActualOrdinaryHistoryStep)(n:ℕ):=RawTopOriginalJointTangent432 (rawTopNativeExpandFine432 step n) (rawTopNativeExpandCoarse432 n)
def rawTopNativeGaugeExpandSlot432(step:ActualOrdinaryHistoryStep)(n:ℕ)(z:LiftVector)(r:MidResidue step.L)(c:Fin 3):
    RawTopNativeGaugeExpand432 step n:=by
  let N:=rawTopNativeExpandFine432 step n
  let M:=rawTopNativeExpandCoarse432 n
  letI:NeZero N.val:=⟨N.ne_zero⟩
  letI:NeZero M.val:=⟨M.ne_zero⟩
  exact (rawTopNativeGaugeCellEquiv432 (N:=N) (M:=M) (step:=step) (hNM:=rfl)).symm (fun j=>(z j:ZMod M.val),r,c)
def rawTopNativeJointExpandSlot432(step:ActualOrdinaryHistoryStep)(n:ℕ)(z:LiftVector)(r:RawTopBlochSlot432 step.L)(c:Fin 3):
    RawTopNativeJointExpand432 step n:=by
  let N:=rawTopNativeExpandFine432 step n
  let M:=rawTopNativeExpandCoarse432 n
  letI:NeZero N.val:=⟨N.ne_zero⟩
  letI:NeZero M.val:=⟨M.ne_zero⟩
  exact (rawTopNativeJointCellEquiv432 (N:=N) (M:=M) (step:=step) (hNM:=rfl)).symm (fun j=>(z j:ZMod M.val),r,c)
def rawTopNativeGaugeExpandEntry432(step:ActualOrdinaryHistoryStep)
    (A:∀n:ℕ,Matrix (RawTopNativeGaugeExpand432 step n) (RawTopNativeGaugeExpand432 step n) ℝ)
    (x y:LiftVector)(r s:MidResidue step.L)(c d:Fin 3)(n:ℕ):ℝ:=
  A n (rawTopNativeGaugeExpandSlot432 step n x r c) (rawTopNativeGaugeExpandSlot432 step n y s d)
def rawTopNativeGaugeJointExpandEntry432(step:ActualOrdinaryHistoryStep)
    (B:∀n:ℕ,Matrix (RawTopNativeGaugeExpand432 step n) (RawTopNativeJointExpand432 step n) ℝ)
    (x y:LiftVector)(r:MidResidue step.L)(s:RawTopBlochSlot432 step.L)(c d:Fin 3)(n:ℕ):ℝ:=
  B n (rawTopNativeGaugeExpandSlot432 step n x r c) (rawTopNativeJointExpandSlot432 step n y s d)
def rawTopNativeGaugeJointFamilyCaps432(step:ActualOrdinaryHistoryStep)
    (A:∀n:ℕ,Matrix (RawTopNativeGaugeExpand432 step n) (RawTopNativeGaugeExpand432 step n) ℝ)
    (B:∀n:ℕ,Matrix (RawTopNativeGaugeExpand432 step n) (RawTopNativeJointExpand432 step n) ℝ)(ρ KA KB:ℝ):Prop:=
    ∀n:ℕ,let N:=rawTopNativeExpandFine432 step n;let M:=rawTopNativeExpandCoarse432 n
      letI:NeZero N.val:=⟨N.ne_zero⟩
      letI:NeZero M.val:=⟨M.ne_zero⟩
      letI:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
      rawTopNativeRectCap432 (rawTopNativeFineGaugeAnchor432 N M step.L) (rawTopNativeFineGaugeAnchor432 N M step.L) ρ (A n) KA∧
      rawTopNativeRectCap432 (rawTopNativeFineGaugeAnchor432 N M step.L)
        (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L) ρ (B n) KB
end Step17Source.Occupied.Marked
