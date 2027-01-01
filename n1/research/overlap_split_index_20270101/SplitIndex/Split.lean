import SplitIndex.Children

/-! A split with an arbitrary finite permutation preserves the index. The transverse shifts are copied. -/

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
variable [Nonempty I]

theorem child_index (π : Equiv.Perm P) (w : Tight W) :
    signIndex (child W μ p π).H = signIndex W.H := by
  letI : Nonempty P := ⟨p⟩
  induction π using Equiv.Perm.swap_induction_on' with
  | one => rw [child_one, parent_index W μ p w]
  | mul_swap π x y _ ih =>
    have e (j : Fin 4) (h : μ ≠ j) :
        Commute (rows (Equiv.swap x y)) ((child W μ p π).T j) := by
      rw [child_off _ _ _ _ _ h.symm]
      exact rows_commute _ _
    have u := turn_index (child_tight W μ p w π) μ
      (child_valid_again W μ p π (Equiv.swap x y)) (rows_swap x y) e
    rw [compose] at u
    exact u.trans ih

theorem perturbed (π : Equiv.Perm P) (w : Tight W)
    {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    (V : WilsonFrame J) (b : Tight V) (M : Matrix J (P × I) ℂ)
    (src : Mᴴ * M = 1) (dst : M * Mᴴ = 1)
    (g : ∀ i, V.gamma i * M = M * diag (fun _ => W.gamma i))
    (c : V.chir * M = M * diag (fun _ => W.chir))
    (d : ∑ i, ‖V.T i * M - M * (child W μ p π).T i‖ ≤ 1/2) :
    signIndex V.H = signIndex W.H := by
  letI : Nonempty P := ⟨p⟩
  refine (transfer_shifts M src dst (child_tight W μ p w π) b ?_ ?_ d).trans
    (child_index W μ p π w)
  · intro i
    rw [child_gamma,g]
  · rw [child_chir,c]

end SplitIndex

#print axioms SplitIndex.child_index
#print axioms SplitIndex.perturbed
