import Endpoint.Reduced
import Endpoint.Tuple

/-! Identity for the full weighted absolute sum of the difference, with one independently chosen height at every position. -/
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
variable {C : α × σ → F → F} {p : α → σ → ℝ}
variable {A t X : ℝ} {x y : α} {l : List α} {Z : List (α × σ) → F}
  {b' : α × σ → α × σ → ℂ}

theorem join_run (l r : List α) (f : List (α × σ) → ℝ) :
    run w (l++r) f = run w l (fun u => run w r (fun v => f (u++v))) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append,run,run]
    exact sum_congr rfl fun i _ => congrArg (w a i * ·) (ih _)

omit [Fintype σ] in
theorem tagged (he : ∀ a ∈ l, ∀ i, b' (a,i) = b (a,i)) (z : Fin l.length → σ) :
    ∀ v ∈ word l z, b' v = b v := by
  intro v h
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
  exact he _ (List.get_mem l j) _

def rest (w : α → σ → ℝ) (Y : List (α × σ) → F) (l : List α)
    (x y : α) (r : σ → σ → ℂ) :=
  ∑ z : Fin l.length → σ, weight w l z *
    ∑ i, w x i * ∑ j, w y j *
      ‖Y (word l z ++ [(x,i),(y,j)]) - r i j • Y (word l z)‖

theorem terminal (h : expands b C Y) (h' : expands b' C Z)
    (lin : ∀ i x y (s : ℂ), C i (x - s • y) = C i x - s • C i y)
    (he : ∀ a ∈ l, ∀ i, b' (a,i) = b (a,i)) (e : Z [] = Y [])
    (r : σ → σ → ℂ) (hd : ∀ i j, b (x,i) (y,j) - b' (x,i) (y,j) = r i j) :
    rest w Y l x y r = value w Z (l ++ [x,y]) := by
  rw [value,join_run,run_eq,rest]
  refine sum_congr rfl fun z _ => ?_
  rw [run]
  refine congrArg (weight w l z * ·) (sum_congr rfl fun i _ => ?_)
  rw [run]
  refine congrArg (w x i * ·) (sum_congr rfl fun j _ => ?_)
  simp only [run]
  rw [splice h h' e lin _ _ _ rfl (by simp) (tagged he z),differenceEdge,hd]

#print axioms Endpoint.join_run
#print axioms Endpoint.tagged
#print axioms Endpoint.rest
#print axioms Endpoint.terminal

end Endpoint
end
