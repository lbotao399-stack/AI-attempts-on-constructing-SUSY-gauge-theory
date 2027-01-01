import SplitIndex.Turn
import SplitIndex.Stop
import SplitIndex.Stack

/-! Padding a Wilson frame by arbitrarily many children with a stationary longitudinal shift. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
open WilsonCompare XuGap.ActualU1BlockShiftU01
namespace SplitIndex

variable {I : Type} [Fintype I] [DecidableEq I]
variable (W : WilsonFrame I)
variable (μ : Fin 4)

theorem hold_turn :
    turn (hold W μ) μ (-1) (valid_one _).neg = stop W μ := by
  refine frame_ext (fun i => ?_) (fun _ => rfl) rfl
  by_cases e : i = μ <;> simp [turn,hold,stop,place,e]

theorem hold_index [Nonempty I] (w : Tight W) : signIndex (hold W μ).H = 0 := by
  have h := turn_index (hold_tight W μ w) μ (valid_one _).neg
    (by simp) (fun j _ => (Commute.one_left _).neg_left)
  rw [hold_turn,stop_index] at h
  exact h.symm

variable {P : Type} [Fintype P] [DecidableEq P] (p : P)

def padded (p : P) (j : P) := if j = p then W else hold W μ

omit [Fintype P] in
theorem padded_tight (w : Tight W) (j : P) : Tight (padded W μ p j) := by
  unfold padded
  split
  · exact w
  · exact hold_tight W μ w

def parent := stack (padded W μ p)

theorem parent_tight (w : Tight W) : Tight (parent W μ p) :=
  stack_tight _ (padded_tight W μ p w)

theorem parent_index [Nonempty I] (w : Tight W) : signIndex (parent W μ p).H = signIndex W.H := by
  letI : Nonempty P := ⟨p⟩
  rw [parent,stack_index _ (padded_tight W μ p w),Finset.sum_eq_single p]
  · simp [padded]
  · intro j _ d
    rw [padded,if_neg d,hold_index W μ w]
  · simp

end SplitIndex

#print axioms SplitIndex.hold_turn
#print axioms SplitIndex.hold_index
#print axioms SplitIndex.padded_tight
#print axioms SplitIndex.parent_tight
#print axioms SplitIndex.parent_index
