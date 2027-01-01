import SplitIndex.Replace

/-! Rotate one transport by a unitary commuting with the other three. -/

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

variable {W V : WilsonFrame I} {A : Matrix I I ℂ}

theorem frame_ext (t : ∀ i, W.T i = V.T i) (g : ∀ i, W.gamma i = V.gamma i)
    (c : W.chir = V.chir) : W = V := by
  have h := funext t
  have j := funext g
  cases W
  cases V
  simp only at h j c
  subst_vars
  rfl

theorem tight_any (w : Tight W) {i j : Fin 4} (e : i ≠ j) :
    Switch (W.T i) (W.T j) (1/48) := by
  rcases lt_or_gt_of_ne e with q | q
  · exact w i j q
  · exact flip_switch (w j i q)

theorem multiply_switch {B C : Matrix I I ℂ} {r : ℝ}
    (a : star A*A = 1) (e : Commute A C) (h : Switch B C r) :
    Switch (A*B) C r := by
  unfold Switch
  rw [mul_assoc,← mul_assoc C,← e.eq,mul_assoc A C,← mul_sub,unit_rect _ _ a]
  exact h

def turn (W : WilsonFrame I) (μ : Fin 4) (A : Matrix I I ℂ) (a : Valid W A) :=
  place W μ (A * W.T μ) (a.mul (valid_shift W μ))

theorem turn_tight (w : Tight W) (μ : Fin 4) (a : Valid W A)
    (u : ∀ j, μ ≠ j → Commute A (W.T j)) : Tight (turn W μ A a) := by
  apply place_tight w
  exact fun j e => multiply_switch a.left (u j e) (tight_any w e)

theorem turn_one (W : WilsonFrame I) (μ : Fin 4) (a : Valid W 1) :
    turn W μ 1 a = W := by
  refine frame_ext (fun i => ?_) (fun _ => rfl) rfl
  by_cases e : i = μ <;> simp [turn, place,e]

end SplitIndex

#print axioms SplitIndex.frame_ext
#print axioms SplitIndex.tight_any
#print axioms SplitIndex.multiply_switch
#print axioms SplitIndex.turn_tight
#print axioms SplitIndex.turn_one
