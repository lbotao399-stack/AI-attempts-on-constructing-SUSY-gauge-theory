import ActualOldRegisterPositiveRowsUnified432

/-! Literal centered digit family of the actual fixed-cell A0 gauge symbol.
The physical offset formula is exactly value mod L minus floor((L-1)/2).
One common admitted fixed-history strip, compact smaller box, and finite
actual L^4 residues ×16 scalar entries give a genuine common bound before
any Fourier read, independent of the physical period. Not an all-history
quantitative strip, not the fermion compression resolvent. -/
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Set XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix Matrix.Norms.Elementwise
def actualA0CenteredResidueLift432 (step:ActualOrdinaryHistoryStep)(r:HistAlias step.L):LiftVector:=
  fun i=>((r i).val:ℤ)-(((step.L-1)/2:ℕ):ℤ)
def actualA0PhysicalResidueDigit432 (step:ActualOrdinaryHistoryStep){n:ℕ}(x:Fin 4→ZMod n):HistAlias step.L:=
  fun i=>⟨(x i).val%step.L,Nat.mod_lt _ step.hL⟩
theorem actualA0PhysicalResidueLiftFormula432 (step:ActualOrdinaryHistoryStep){n:ℕ}(x:Fin 4→ZMod n)(i:Fin 4):
    actualA0CenteredResidueLift432 step (actualA0PhysicalResidueDigit432 step x) i=
      ((x i).val%step.L:ℤ)-(((step.L-1)/2:ℕ):ℤ):=rfl

end
end Step17Source.Occupied.HardTwo
