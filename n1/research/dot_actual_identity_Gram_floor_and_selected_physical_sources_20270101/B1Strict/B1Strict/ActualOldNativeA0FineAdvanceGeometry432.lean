import ActualOldNativeA0FineParentSeam432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section

def actualOldNativeA0FineAdvance432 {N:ℕ+}(x:A0NativeSite432 N)(μ:Fin 4):A0NativeSite432 N:=
  x+Pi.single μ 1

def actualOldNativeA0CenteredLift432 (step:ActualOrdinaryHistoryStep){N:ℕ+}(x:A0NativeSite432 N):LiftVector:=
  actualA0CenteredResidueLift432 step (actualA0PhysicalResidueDigit432 step x)

theorem actualOldNativeA0FineAdvanceGeometry432 {N M:ℕ+}(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(hN:1<N.val)(x:A0NativeSite432 N)(μ:Fin 4):
    let b:ℕ:=if (x μ).val%step.L+1=step.L then 1 else 0
    actualA0NativeStationaryParent432 (M:=M) step (actualOldNativeA0FineAdvance432 x μ)=
      actualA0NativeStationaryParent432 (M:=M) step x+Pi.single μ (b:ZMod M.val) ∧
    actualOldNativeA0CenteredLift432 step (actualOldNativeA0FineAdvance432 x μ)=
      actualOldNativeA0CenteredLift432 step x+Pi.single μ (1:ℤ)-Pi.single μ ((step.L:ℤ)*(b:ℤ)):=by
  letI : NeZero N.val:=⟨N.ne_zero⟩
  letI : NeZero M.val:=⟨M.ne_zero⟩
  have hd:=actualOldNativeA0DigitAdvance432 hNM step.hL hN (x μ)
  dsimp only
  constructor
  · funext k
    by_cases hk:k=μ
    · subst k
      simpa [actualA0NativeStationaryParent432,actualOldNativeA0FineAdvance432] using hd.1
    · simp [actualA0NativeStationaryParent432,actualOldNativeA0FineAdvance432,hk]
  · funext k
    by_cases hk:k=μ
    · subst k
      have hh:=hd.2
      unfold actualOldNativeA0CenteredLift432
      rw [actualA0PhysicalResidueLiftFormula432,Pi.sub_apply,Pi.add_apply,actualA0PhysicalResidueLiftFormula432]
      simp only [Pi.single_eq_same,actualOldNativeA0FineAdvance432,Pi.add_apply]
      -- Int nat modulus of the original nonnegative coordinate is exact.
      simp only [Int.natCast_mod] at hh
      omega
    · unfold actualOldNativeA0CenteredLift432
      rw [actualA0PhysicalResidueLiftFormula432,Pi.sub_apply,Pi.add_apply,actualA0PhysicalResidueLiftFormula432]
      simp [actualOldNativeA0FineAdvance432,hk]

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0FineAdvanceGeometry432
