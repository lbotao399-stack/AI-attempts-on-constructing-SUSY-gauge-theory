import ActualOrdinaryA0ComplexCellSeam432
import Mathlib.Tactic
set_option maxHeartbeats 1000000

/-! Original true A0 cell Fourier sum, arbitrary ordered fine forward
differences. Each step inserts one exact fine alias multiplier
exp(i kμ)-1; no loss or replacement by coarse derivative. The
actual estimate of those alias multipliers in a common strip is
separate. -/
noncomputable section
open scoped Matrix BigOperators
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851

def actualOldFineShift432 (μ:Fin 4) (r:LiftVector):LiftVector:=r+Pi.single μ 1
def actualOldA0FineDiff432 (μ:Fin 4) (f:LiftVector→Matrix (Fin 4) (Fin 4) ℂ)
    (r:LiftVector):Matrix (Fin 4) (Fin 4) ℂ:=f (actualOldFineShift432 μ r)-f r
def actualOldA0OrderedFineDiff432 : List (Fin 4)→
    (LiftVector→Matrix (Fin 4) (Fin 4) ℂ)→LiftVector→Matrix (Fin 4) (Fin 4) ℂ
  | [],f => f
  | μ::rest,f => actualOldA0FineDiff432 μ (actualOldA0OrderedFineDiff432 rest f)

theorem actualOldA0CellPhaseShift432 (k:HistMomentum)(μ:Fin 4)(r:LiftVector):
    actualA0ComplexCellPhase432 k (actualOldFineShift432 μ r)=
      actualA0ComplexCellPhase432 k r * Complex.exp (Complex.I*k μ):=by
  unfold actualA0ComplexCellPhase432 actualOldFineShift432
  rw [←Complex.exp_add]
  congr 1
  simp only [Pi.add_apply,Int.cast_add,mul_add,Finset.sum_add_distrib]
  have hs:(∑i:Fin 4,k i*(((Pi.single μ (1:ℤ):LiftVector) i:ℤ):ℂ))=k μ:=by
    rw [Finset.sum_eq_single μ]
    · simp
    · intro x hx hne
      simp [Pi.single_apply,hne]
    · simp
  rw [hs]

theorem actualOldA0OrderedFineDifference432
    (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (axes:List (Fin 4))(r:LiftVector)(p:HistMomentum):
    actualOldA0OrderedFineDiff432 axes (fun r=>actualA0ComplexCellSymbol432 S step r p) r=
      ∑l:HistAlias step.L,
        (actualA0ComplexCellPhase432 (histAliasMomentum step.L p l) r *
          (axes.map (histQ (histAliasMomentum step.L p l))).prod) •
        actualRegularA0Alias S step p l :=by
  induction axes generalizing r with
  | nil=>simp [actualOldA0OrderedFineDiff432,actualA0ComplexCellSymbol432]
  | cons μ rest ih=>
    rw [actualOldA0OrderedFineDiff432,actualOldA0FineDiff432,ih,ih,
      ←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [actualOldA0CellPhaseShift432,←sub_smul,List.map_cons,List.prod_cons]
    congr 1
    unfold histQ
    ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldA0CellPhaseShift432
#print axioms Step17Source.Occupied.HardTwo.actualOldA0OrderedFineDifference432

noncomputable section
open scoped Matrix BigOperators
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851

theorem actualOldA0CellPhaseCoarseShift432 (step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L)(μ:Fin 4)(r:LiftVector):
    actualA0ComplexCellPhase432 (histAliasMomentum step.L p l)
      (r+Pi.single μ (step.L:ℤ))=
      actualA0ComplexCellPhase432 (histAliasMomentum step.L p l) r *
        Complex.exp (Complex.I*p μ):=by
  let k:=histAliasMomentum step.L p l
  change actualA0ComplexCellPhase432 k (r+(Pi.single μ (step.L:ℤ):LiftVector))=actualA0ComplexCellPhase432 k r*Complex.exp (Complex.I*p μ)
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  have he:k μ*(step.L:ℂ)=
      p μ+(2*Real.pi:ℂ)*(((l μ).val:ℤ)-(((step.L-1)/2:ℕ):ℤ):ℤ):=by
    unfold k histAliasMomentum
    field_simp [hL]
    push_cast
    have hc : (((step.L-1)/2:ℕ):ℂ) = (((((step.L-1:ℕ):ℤ)/2):ℤ):ℂ) := by
      simpa only [Int.cast_natCast,Nat.cast_ofNat] using congrArg (fun n : ℤ => (n : ℂ)) (Int.natCast_div (step.L-1) 2)
    rw [hc]
  unfold actualA0ComplexCellPhase432
  rw [←Complex.exp_add]
  simp only [Pi.add_apply,Int.cast_add,mul_add,Finset.sum_add_distrib]
  have hs:(∑i:Fin 4,k i*(((Pi.single μ (step.L:ℤ):LiftVector) i:ℤ):ℂ))=
      k μ*(step.L:ℂ):=by
    rw [Finset.sum_eq_single μ]
    · simp
    · intro x hx hne
      simp [hne]
    · simp
  rw [hs,he]
  rw [Complex.exp_add,Complex.exp_add,actualHistoryExpIntegerPeriod432]

/-- Physical cell extension across one whole coarse cell recovers
the true coarse translation phase, preserving the original alias signs. -/
theorem actualOldA0CellSymbolCoarseShift432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(μ:Fin 4)(r:LiftVector):
    actualA0ComplexCellSymbol432 S step (r+Pi.single μ (step.L:ℤ)) p=
      Complex.exp (Complex.I*p μ) • actualA0ComplexCellSymbol432 S step r p:=by
  unfold actualA0ComplexCellSymbol432
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  rw [actualOldA0CellPhaseCoarseShift432,smul_smul,mul_comm]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldA0CellPhaseCoarseShift432
#print axioms Step17Source.Occupied.HardTwo.actualOldA0CellSymbolCoarseShift432
