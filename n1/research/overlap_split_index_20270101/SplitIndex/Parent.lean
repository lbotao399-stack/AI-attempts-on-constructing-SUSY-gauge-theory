import SplitIndex.Permutation
import SplitIndex.Hold

/-! The distinguished child carries the parent shift. Every other direction is copied. -/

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
variable (W : WilsonFrame I) (μ : Fin 4) (p : P)

theorem parent_gamma (i : Fin 4) :
    (parent W μ p).gamma i = diag (fun _ => W.gamma i) := by
  change diag (fun j => (padded W μ p j).gamma i) = _
  apply congrArg diag
  funext j
  unfold padded
  split <;> rfl

theorem parent_chir :
    (parent W μ p).chir = diag (fun _ => W.chir) := by
  change diag (fun j => (padded W μ p j).chir) = _
  apply congrArg diag
  funext j
  unfold padded
  split <;> rfl

theorem parent_axis :
    (parent W μ p).T μ = diag (fun j => if j = p then W.T μ else 1) := by
  change diag (fun j => (padded W μ p j).T μ) = _
  apply congrArg diag
  funext j
  by_cases h : j = p <;> simp [padded,hold,place,h]

theorem parent_off (i : Fin 4) (e : i ≠ μ) :
    (parent W μ p).T i = diag (fun _ => W.T i) := by
  change diag (fun j => (padded W μ p j).T i) = _
  apply congrArg diag
  funext j
  by_cases h : j = p <;> simp [padded,hold,place,h,e]

theorem child_valid (π : Equiv.Perm P) : Valid (parent W μ p) (rows π) := by
  refine ⟨rows_left _,rows_right _,fun i => ?_,?_⟩
  · rw [parent_gamma]; exact (rows_commute _ _).symm
  · rw [parent_chir]; exact (rows_commute _ _).symm

def child (π : Equiv.Perm P) :=
  turn (parent W μ p) μ (rows π) (child_valid W μ p π)

theorem child_tight (w : Tight W) (π : Equiv.Perm P) :
    Tight (child W μ p π) := by
  apply turn_tight (parent_tight W μ p w)
  intro j e
  rw [parent_off _ _ _ _ e.symm]
  exact rows_commute _ _

end SplitIndex

#print axioms SplitIndex.parent_gamma
#print axioms SplitIndex.parent_chir
#print axioms SplitIndex.parent_axis
#print axioms SplitIndex.parent_off
#print axioms SplitIndex.child_valid
#print axioms SplitIndex.child_tight
