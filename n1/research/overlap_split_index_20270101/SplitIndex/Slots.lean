import WilsonCompare.Comparison

/-! Additivity for any finite list of diagonal blocks, with the same sign series throughout. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
open WilsonCompare XuGap.ActualU1BlockShiftU01
namespace SplitIndex

variable {P I : Type} [Fintype P] [DecidableEq P] [Fintype I] [DecidableEq I]

def diag (H : P → Matrix I I ℂ) := blockShift (Equiv.refl P) H

def enter (p : P) : Matrix (P × I) I ℂ :=
  fun x j => if x.1 = p then (1 : Matrix I I ℂ) x.2 j else 0

theorem column (A : Full P I) (p : P) (i : P × I) (j : I) :
    (A * enter (I:=I) p) i j = A i (p,j) := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,enter,Matrix.one_apply]

omit [Fintype P] in
theorem row (B : Matrix I I ℂ) (p : P) (i : P × I) (j : I) :
    (enter (I:=I) p * B) i j = if i.1 = p then B i.2 j else 0 := by
  by_cases h : i.1 = p <;> simp [Matrix.mul_apply,enter,h,Matrix.one_apply]

theorem enter_diag (H : P → Matrix I I ℂ) (p : P) :
    diag H * enter p = enter p * H p := by
  ext ⟨r,i⟩ j
  rw [column,row]
  simp only [diag,blockShift,Equiv.refl_apply]
  by_cases e : r=p
  · simp [e]
  · simp [e,Ne.symm e]

variable [Nonempty P] [Nonempty I]

theorem sign_diag (H : P → Matrix I I ℂ) (a : ∀ p, Covered (H p))
    (b : Covered (diag H)) :
    matrixSign (diag H) = diag (fun p => matrixSign (H p)) := by
  ext ⟨r,i⟩ ⟨p,j⟩
  have e := congrArg (fun A => A (r,i) j) (natural (a p) b (enter_diag H p))
  dsimp only at e
  rw [column,row] at e
  rw [e]
  by_cases q : r=p
  · subst r
    simp [diag,blockShift]
  · simp [diag,blockShift,q,Ne.symm q]

theorem sum_index (H : P → Matrix I I ℂ) (a : ∀ p, Covered (H p))
    (b : Covered (diag H)) :
    signIndex (diag H) = ∑ p, signIndex (H p) := by
  have k (A : P → Matrix I I ℂ) : (diag A).trace = ∑ p, (A p).trace := by
    simp [Matrix.trace,Fintype.sum_prod_type,diag,blockShift]
  simp only [signIndex,sign_diag H a b,k,Finset.sum_neg_distrib,← Finset.sum_div]

end SplitIndex

#print axioms SplitIndex.column
#print axioms SplitIndex.row
#print axioms SplitIndex.enter_diag
#print axioms SplitIndex.sign_diag
#print axioms SplitIndex.sum_index
