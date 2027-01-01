import ChargeLimit.GLJet

/-! The charged covariant difference and the massive scalar ghost, with exact endpoint phases. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
  [DecidableEq A] [DecidableEq B] [DecidableEq D]

def inc (a b : Fin 4) : ℂ := if a = b then 1 else 0

@[simp] lemma inc_eq (a : Fin 4) : inc a a = 1 := if_pos rfl
lemma inc_symm (a b : Fin 4) : inc a b = inc b a := by simp [inc,eq_comm]
@[simp] lemma inc_conj (a b : Fin 4) : star (inc a b) = inc a b := by simp [inc]

def grad (l : ℝ) (i : Fin 4) : Jet Pol Sc where
  base r _ u := of fun a _ => -diff r u a
  hop r _ u _ := of fun a _ => -(l:ℂ) * Complex.I * inc a i * z r u a
  both r _ u _ := of fun a _ => (r:ℂ) * (l:ℂ)^2 * inc a i * z r u a

def ghost (l : ℝ) (i : Fin 4) : Jet Sc Sc :=
  ((grad l i).adj.mul (grad l i)).add (Jet.unit Sc).mass

def denom (r h : ℝ) (u : Space) := lap r u + h^2

def Safe (r h : ℝ) (u : Space) := h ≠ 0 ∨ Infrared.Safe r u

lemma Safe.pos (hs : Safe r h u) : 0 < denom r h u := by
  unfold denom
  rcases hs with hh|hu
  · exact add_pos_of_nonneg_of_pos (lap_nonnegative _ _) (sq_pos_of_ne_zero hh)
  exact add_pos_of_pos_of_nonneg (lap_pos hu) (sq_nonneg _)

lemma Safe.zero (hu : ‖u‖ = 1) : Safe 0 0 u := by
  right
  refine ⟨norm_ne_zero_iff.mp (by rw [hu]; norm_num),fun _ => ?_⟩
  rw [zero_mul,abs_zero]
  positivity

end ChargeLimit.VectorLoop
