import Endpoint.Remove

/-! The exact alternating expansion leaves all other slots in their original order. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Finset
variable {α σ : Type} [Fintype σ] {w : α → σ → ℝ}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {b : α × σ → α × σ → ℂ}
  {Y : List (α × σ) → F} {a : α} {B : ℝ}

def cross (b : α × σ → α × σ → ℂ) (q : α × σ) :
    List (α × σ) → (List (α × σ) → F) → F
  | [], _ => 0
  | t :: r, Y => b q t • Y r - cross b q r (fun u => Y (t::u))

def expands (b : α × σ → α × σ → ℂ) (C : α × σ → F → F)
    (Y : List (α × σ) → F) :=
  ∀ q r, Y (q::r) = C q (Y r) + cross b q r Y

def value (w : α → σ → ℝ) (Y : List (α × σ) → F) (l : List α) :=
  run w l (fun r => ‖Y r‖)

def crossing (b : α × σ → α × σ → ℂ) (w : α → σ → ℝ)
    (Y : List (α × σ) → F) (a : α) (l : List α) :=
  ∑ i, w a i * run w l (fun r => ‖cross b (a,i) r Y‖)

def line (b : α × σ → α × σ → ℂ) (w : α → σ → ℝ) (a x : α) :=
  ∑ i, w a i * ∑ j, w x j * ‖b (a,i) (x,j)‖

omit [NormedSpace ℂ F] in
theorem value_pos (hw : ∀ x i, 0 ≤ w x i) (Y : List (α × σ) → F) (l : List α) :
    0 ≤ value w Y l := run_pos hw _ (fun _ => norm_nonneg _)

omit [NormedSpace ℂ F] in
theorem value_cons (w : α → σ → ℝ) (Y : List (α × σ) → F) (x : α) (l : List α) :
    value w Y (x::l) =
      ∑ j, w x j * value w (fun r => Y ((x,j)::r)) l := by rfl

theorem peel (hw : ∀ x i, 0 ≤ w x i) (x : α) (l : List α) (i j : σ) :
    run w l (fun r => ‖cross b (a,i) ((x,j)::r) Y‖) ≤
      ‖b (a,i) (x,j)‖ * value w Y l +
        run w l (fun r => ‖cross b (a,i) r (fun u => Y ((x,j)::u))‖) := by
  rw [value,← run_scalar,← run_add]
  refine run_mono hw _ fun r => ?_
  rw [cross]
  exact (norm_sub_le _ _).trans_eq (by rw [norm_smul])

#print axioms Endpoint.cross
#print axioms Endpoint.expands
#print axioms Endpoint.value
#print axioms Endpoint.crossing
#print axioms Endpoint.line
#print axioms Endpoint.value_pos
#print axioms Endpoint.value_cons
#print axioms Endpoint.peel

end Endpoint
end
