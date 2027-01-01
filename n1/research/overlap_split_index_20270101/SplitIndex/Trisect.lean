import SplitIndex.Split

/-! Place the old shift only in the row from child 2 to child 0. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
open WilsonCompare XuGap.ActualU1BlockShiftU01
namespace SplitIndex

def cycle : Equiv.Perm (Fin 3) :=
  (Equiv.swap 0 1).trans (Equiv.swap 0 2)

theorem cycle_apply (j : Fin 3) : cycle j = j + 1 := by decide +revert

theorem returns (j : Fin 3) : cycle j = 0 ↔ j = 2 := by decide +revert

variable {I : Type} [Fintype I] [DecidableEq I]
variable (W : WilsonFrame I) (μ : Fin 4)

def along := blockShift cycle (fun j => if j = 2 then W.T μ else 1)

theorem at_axis :
    (child W μ 0 cycle).T μ = along W μ := by
  rw [child_entries,along]
  simp only [returns]

theorem at_transverse {i : Fin 4} (h : i ≠ μ) :
    (child W μ 0 cycle).T i = diag (fun _ => W.T i) :=
  child_off W μ 0 cycle i h

variable {J : Type} [Fintype J] [DecidableEq J]
    (V : WilsonFrame J) (M : Matrix J (Fin 3 × I) ℂ)

theorem budget
    (l : V.T μ * M = M * along W μ)
    (d : ∀ i, i ≠ μ → ‖V.T i * M - M * diag (fun _ => W.T i)‖ ≤ 1/6) :
    ∑ i, ‖V.T i * M - M * (child W μ 0 cycle).T i‖ ≤ 1/2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ μ),at_axis,l,sub_self,norm_zero,zero_add]
  refine (Finset.sum_le_sum (g := fun _ => (1/6 : ℝ)) ?_).trans ?_
  · intro i h
    have e := (Finset.mem_erase.mp h).1
    rw [at_transverse _ _ e]
    exact d i e
  · rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ μ),Finset.card_univ,
      Fintype.card_fin]
    norm_num

theorem trisect [Nonempty I] [Nonempty J] (w : Tight W) (b : Tight V)
    (src : Mᴴ * M = 1) (dst : M * Mᴴ = 1)
    (g : ∀ i, V.gamma i * M = M * diag (fun _ => W.gamma i))
    (c : V.chir * M = M * diag (fun _ => W.chir))
    (l : V.T μ * M = M * along W μ)
    (d : ∀ i, i ≠ μ → ‖V.T i * M - M * diag (fun _ => W.T i)‖ ≤ 1/6) :
    signIndex V.H = signIndex W.H :=
  perturbed W μ 0 cycle w V b M src dst g c (budget W μ V M l d)

end SplitIndex

#print axioms SplitIndex.cycle_apply
#print axioms SplitIndex.returns
#print axioms SplitIndex.at_axis
#print axioms SplitIndex.at_transverse
#print axioms SplitIndex.budget
#print axioms SplitIndex.trisect
