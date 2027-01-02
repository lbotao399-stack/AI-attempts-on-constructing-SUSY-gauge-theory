import ActualOldNativeA0StoredPhaseRead432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators
variable {N M:ℕ+}
local instance actionReadN:NeZero N.val:=⟨N.ne_zero⟩
local instance actionReadM:NeZero M.val:=⟨M.ne_zero⟩
theorem actualOldNativeA0AdvanceEndpoint432(step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)
    (x:Site N.val)(a:Fin 4)(z:LiftVector):
    rawTopNativeA0PhysicalEndpoint432 (M:=M) step (advance x a)
      (z-actualOldNativeA0DigitCarry432 step x a)=
    rawTopNativeA0PhysicalEndpoint432 (M:=M) step x z:=by
  unfold rawTopNativeA0PhysicalEndpoint432
  congr 1
  funext k
  rw [(actualOldNativeA0StoredDigitAdvance432 step hn x a k).2]
  simp only [Pi.sub_apply,Int.cast_sub]
  ring
theorem actualOldNativeA0StoredAdvanceAction432(steps:List ActualOrdinaryHistoryStep)
    (step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)
    (B:RawTopPhysicalPotential432 M.val)(x:Site N.val)(a i:Fin 4)(c:Fin 3):
    rawTopOriginalNativeStationaryA0432 N M steps step B (advance x a,i) c =
      ∑'z:LiftVector,∑j:Fin 4,
        actualOldNativeA0UnrestrictedCoeff432 (actualOldDiagonalHistory432 steps) step
          (actualA0CenteredResidueLift432 step (actualA0OriginalNativeRegisteredResidue432 step x)+Pi.single a 1) z i j*
          B (rawTopNativeA0PhysicalEndpoint432 (M:=M) step x z,j) c:=by
  let carry:=actualOldNativeA0DigitCarry432 step x a
  let E:LiftVector≃LiftVector:=Equiv.subRight carry
  let f:LiftVector→ℝ:=fun d=>∑j:Fin 4,
    actualA0LiteralCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step
      (actualA0OriginalNativeRegisteredResidue432 step (advance x a)) i j d*
      B (rawTopNativeA0PhysicalEndpoint432 (M:=M) step (advance x a) d,j) c
  change (∑'d:LiftVector,f d)=_
  rw [← E.tsum_eq f]
  apply tsum_congr
  intro z
  unfold f
  change (∑j:Fin 4,actualA0LiteralCenteredPhysicalCoeff432 _ step
    (actualA0OriginalNativeRegisteredResidue432 step (advance x a)) i j (z-carry)*
    B (rawTopNativeA0PhysicalEndpoint432 (M:=M) step (advance x a) (z-carry),j) c)=_
  apply Finset.sum_congr rfl
  intro j _
  rw [←actualOldNativeA0StoredAdvanceCoeff432 (M:=M) (actualOldDiagonalHistory432 steps) step hn x z a i j,
    actualOldNativeA0AdvanceEndpoint432 step hn x a z]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0AdvanceEndpoint432
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0StoredAdvanceAction432
