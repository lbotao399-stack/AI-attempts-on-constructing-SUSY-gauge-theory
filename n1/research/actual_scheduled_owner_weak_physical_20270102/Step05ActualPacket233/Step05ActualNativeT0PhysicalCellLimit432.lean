import Step05ActualNativeG0PhysicalCellLimit432

/-! Literal original T0 = L^-2 G0^-1 on the same expanding
physical centered gauge cells. Its genuine limit is the actual
G0 limit times the same original mass, not a new inverse. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix Topology
open Filter

def rawTopNativeT0PhysicalCellSequence432(step:ActualOrdinaryHistoryStep)
    (x y:LiftVector)(r s:MidResidue step.L)(c d:Fin 3)(m:ℕ):ℝ:=by
  let M:ℕ+:=⟨m+1,Nat.succ_pos m⟩
  let N:ℕ+:=⟨step.L*(m+1),Nat.mul_pos step.hL (Nat.succ_pos m)⟩
  letI:NeZero M.val:=⟨M.ne_zero⟩
  letI:NeZero N.val:=⟨N.ne_zero⟩
  let E:=rawTopNativeGaugeCellEquiv432 (N:=N) (M:=M) (step:=step) (hNM:=rfl)
  exact (rawTopOriginalT0432 N step) (E.symm ((fun i=>(x i:ZMod M.val)),r,c))
    (E.symm ((fun i=>(y i:ZMod M.val)),s,d))

theorem rawTopNativeT0PhysicalCellSequenceEq432(step:ActualOrdinaryHistoryStep)
    (x y:LiftVector)(r s:MidResidue step.L)(c d:Fin 3)(m:ℕ):
    rawTopNativeT0PhysicalCellSequence432 step x y r s c d m=
      ((step.L:ℝ)⁻¹)^2*rawTopNativeG0PhysicalCellSequence432 step x y r s c d m:=by
  unfold rawTopNativeT0PhysicalCellSequence432 rawTopNativeG0PhysicalCellSequence432 rawTopOriginalT0432
  rfl

theorem rawTopNativeT0PhysicalCellLimit432(step:ActualOrdinaryHistoryStep)
    (x y:LiftVector)(r s:MidResidue step.L)(c d:Fin 3)
    (R:ℕ)(hx:∀i,|x i|≤(R:ℤ))(hy:∀i,|y i|≤(R:ℤ)):
    ∃a:ℝ,Tendsto (rawTopNativeT0PhysicalCellSequence432 step x y r s c d) atTop (𝓝 a):=by
  obtain ⟨a,ha⟩:=rawTopNativeG0PhysicalCellLimit432 step x y r s c d R hx hy
  refine ⟨((step.L:ℝ)⁻¹)^2*a,?_⟩
  have h:=ha.const_mul (((step.L:ℝ)⁻¹)^2)
  exact Tendsto.congr' (Eventually.of_forall (fun m=>(rawTopNativeT0PhysicalCellSequenceEq432 step x y r s c d m).symm)) h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeT0PhysicalCellLimit432
