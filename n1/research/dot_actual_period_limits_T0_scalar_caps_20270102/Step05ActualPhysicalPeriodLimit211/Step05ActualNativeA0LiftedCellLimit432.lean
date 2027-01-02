import Step05ActualNativeA0LiftedCellPeriodEntry432
import Step05ActualNativeA0AdmittedCoeffAbs432
import Step05ActualNativeA0AdmittedModeRead432

/-! Genuine entrywise infinite-cover limit of the same original A0
physical matrix on the exact expanding L×M cells. The coefficients
are the actual history Fourier coefficients, absolutely summable
under the original admission, not a new fit or limUnder. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators Topology
open Filter

def rawTopNativeA0LiftedCellSequence432(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (r:HistAlias step.L)(y z:LiftVector)(i j:Fin 4)(c:Fin 3)(m:ℕ):ℝ:=
  let M:ℕ+:=⟨m+1,Nat.succ_pos m⟩
  let N:ℕ+:=⟨step.L*(m+1),Nat.mul_pos step.hL (Nat.succ_pos m)⟩
  letI : NeZero M.val:=⟨M.ne_zero⟩
  letI : NeZero N.val:=⟨N.ne_zero⟩
  let cy:=rawTopNativePeriodizeLiftSite432 (n:=M.val) y
  let C:=actualOldUncutPhysicalCellEquiv432 (N:=N) (M:=M) step.L step.hL (by rfl)
  let x:=C.symm (cy,r)
  rawTopNativeA0PhysicalRootMatrix432 (N:=N) (M:=M) steps step (.inl ((x,i),c))
    ((rawTopNativePeriodizeLiftSite432 (n:=M.val) (y+z),j),c)

theorem rawTopNativeA0LiftedCellLimit432(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (r:HistAlias step.L)(y z:LiftVector)(i j:Fin 4)(c:Fin 3)
    (hAbs:Summable (fun z:LiftVector=>|actualA0LiteralCenteredPhysicalCoeff432
      (actualOldDiagonalHistory432 steps) step r i j z|)):
    Tendsto (rawTopNativeA0LiftedCellSequence432 steps step r y z i j c) atTop
      (𝓝 (actualA0LiteralCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step r i j z)):=by
  let K:=fun z:LiftVector=>actualA0LiteralCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step r i j z
  have he:rawTopNativeA0LiftedCellSequence432 steps step r y z i j c=rawTopNativeLiftedCoverPeriodSum432 K z:=by
    funext m
    unfold rawTopNativeA0LiftedCellSequence432 rawTopNativeLiftedCoverPeriodSum432
    exact rawTopNativeA0PhysicalLiftedCellPeriodEntry432 steps step (by rfl) r y z i j c
  rw [he]
  exact rawTopNativeLiftedCoverPointLimit432 K hAbs z
theorem rawTopNativeA0AdmittedLiftedCellLimit432(J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (r:HistAlias step.L)(y z:LiftVector)(i j:Fin 4)(c:Fin 3):
    Tendsto (rawTopNativeA0LiftedCellSequence432 steps step r y z i j c) atTop
      (𝓝 (actualA0LiteralCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step r i j z)):=by
  apply rawTopNativeA0LiftedCellLimit432
  exact rawTopNativeA0AdmittedCoeffAbs432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs
    (actualA0CenteredResidueLift432 step r) (rawTopNativeA0CenteredResidueBound432 step r) i j

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeA0LiftedCellLimit432

#print axioms Step17Source.Occupied.Marked.rawTopNativeA0AdmittedLiftedCellLimit432
