import SplitIndex.Parent

/-! Compose left row permutations in the order in which a forward shift reads a column. -/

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
variable (π : Equiv.Perm P)

theorem child_gamma (i : Fin 4) :
    (child W μ p π).gamma i = diag (fun _ => W.gamma i) :=
  parent_gamma W μ p i

theorem child_chir :
    (child W μ p π).chir = diag (fun _ => W.chir) :=
  parent_chir W μ p

theorem child_valid_again (τ : Equiv.Perm P) :
    Valid (child W μ p π) (rows τ) :=
  ⟨rows_left _, rows_right _,(child_valid W μ p τ).spin,(child_valid W μ p τ).chir⟩

theorem child_off (i : Fin 4) (e : i ≠ μ) :
    (child W μ p π).T i = diag (fun _ => W.T i) := by
  simp only [child,turn,place,if_neg e]
  exact parent_off W μ p i e

theorem child_axis :
    (child W μ p π).T μ = rows π * (parent W μ p).T μ := by
  simp [child,turn,place]

theorem child_entries :
    (child W μ p π).T μ = blockShift π (fun j => if π j = p then W.T μ else 1) := by
  rw [child_axis,parent_axis,rows_diag]

theorem compose (τ : Equiv.Perm P) :
    turn (child W μ p π) μ (rows τ) (child_valid_again W μ p π τ) =
    child W μ p (π * τ) := by
  refine frame_ext (fun i => ?_) (fun _ => rfl) rfl
  by_cases e : i=μ
  · subst i
    change (if μ = μ then rows τ * (child W μ p π).T μ else (child W μ p π).T μ) = _
    rw [if_pos rfl,child_axis,child_axis,← mul_assoc,rows_mul]
  · simp only [turn,place,if_neg e]
    rw [child_off _ _ _ _ i e,child_off _ _ _ _ i e]

theorem child_one : child W μ p 1 = parent W μ p := by
  refine frame_ext (fun i => ?_) (fun _ => rfl) rfl
  by_cases e : i=μ
  · subst i
    rw [child_axis,rows_one,one_mul]
  · rw [child_off _ _ _ _ _ e, parent_off _ _ _ _ e]

end SplitIndex

#print axioms SplitIndex.child_gamma
#print axioms SplitIndex.child_chir
#print axioms SplitIndex.child_valid_again
#print axioms SplitIndex.child_off
#print axioms SplitIndex.child_axis
#print axioms SplitIndex.child_entries
#print axioms SplitIndex.compose
#print axioms SplitIndex.child_one
