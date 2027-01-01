import ActualOldNativeFourierDifferences432

/-! Actual lifted single-coordinate line. The same physical
matrix alias symbol and coefficient are used at every point.
The scalar finite difference is exactly the original ordered
matrix finite difference inside its physical Fourier integral. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators

theorem actualOldNativeComplexOrderedDiffOuter432 {A:Type}[AddGroup A](k:ℕ)(f:ℕ→A)(n:ℕ):
    actualOldNativeComplexOrderedDiff432 (k+1) f n=
      actualOldNativeComplexOrderedDiff432 k f (n+1)-actualOldNativeComplexOrderedDiff432 k f n:=by
  induction k generalizing f n with
  | zero=>rfl
  | succ k ih=>exact ih (actualOldNativeComplexSequenceDiff432 f) n

def actualOldNativeLiftLine432(r:LiftVector)(μ:Fin 4)(n:ℕ):LiftVector:=
  r+Pi.single μ (n:ℤ)

theorem actualOldNativeLiftLineSucc432(r:LiftVector)(μ:Fin 4)(n:ℕ):
    actualOldNativeLiftLine432 r μ (n+1)=
      actualOldFineShift432 μ (actualOldNativeLiftLine432 r μ n):=by
  funext i
  by_cases h:i=μ
  · subst i
    simp [actualOldNativeLiftLine432,actualOldFineShift432,Int.natCast_succ,add_assoc]
  · simp [actualOldNativeLiftLine432,actualOldFineShift432,Pi.single_eq_of_ne h]

theorem actualOldNativeA0LineDifference432(F:LiftVector→Momentum→Matrix (Fin 4) (Fin 4) ℂ)
    (r:LiftVector)(μ:Fin 4)(a b:Fin 4)(k n:ℕ):
    actualOldNativeComplexOrderedDiff432 k (fun n p=>F (actualOldNativeLiftLine432 r μ n) p a b) n=
      (fun p=>actualOldA0OrderedFineDiff432 (List.replicate k μ) (fun r=>F r p)
        (actualOldNativeLiftLine432 r μ n) a b):=by
  induction k generalizing n with
  | zero=>rfl
  | succ k ih=>
    rw [actualOldNativeComplexOrderedDiffOuter432,ih,ih,actualOldNativeLiftLineSucc432]
    rfl

theorem actualOldNativeTLineDifference432(F:LiftVector→Momentum→Matrix HistTwo HistTwo ℂ)
    (r:LiftVector)(μ:Fin 4)(a b:HistTwo)(k n:ℕ):
    actualOldNativeComplexOrderedDiff432 k (fun n p=>F (actualOldNativeLiftLine432 r μ n) p a b) n=
      (fun p=>actualOldTOrderedFineDiff432 (List.replicate k μ) (fun r=>F r p)
        (actualOldNativeLiftLine432 r μ n) a b):=by
  induction k generalizing n with
  | zero=>rfl
  | succ k ih=>
    rw [actualOldNativeComplexOrderedDiffOuter432,ih,ih,actualOldNativeLiftLineSucc432]
    rfl

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeA0LineDifference432
#print axioms Step17Source.Occupied.Marked.actualOldNativeTLineDifference432
