import Endpoint.Lists

/-! The free endpoint may occupy any position, even for repeated endpoint labels. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Finset
variable {α σ : Type} [Fintype σ] {w : α → σ → ℝ}

def symmetric (f : List (α × σ) → ℝ) := ∀ u v, u.Perm v → f u = f v

theorem run_perm {l r : List α} (hp : l.Perm r)
    {f : List (α × σ) → ℝ} (hs : symmetric f) :
    run w l f = run w r f := by
  induction hp generalizing f with
  | nil => rfl
  | cons x h ih =>
    rw [run,run]
    refine sum_congr rfl fun i _ => ?_
    exact congrArg (w x i * ·) (ih (fun a b p => hs _ _ (p.cons (x,i))))
  | swap x y l =>
    simp only [run,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [mul_left_comm]
    have e : (fun r => f ((y,j)::(x,i)::r)) = fun r => f ((x,i)::(y,j)::r) :=
      funext fun r => hs _ _ (List.Perm.swap _ _ _)
    rw [e]
  | trans _ _ ih jh => exact (ih hs).trans (jh hs)

variable {F : Type} [NormedAddCommGroup F] {Y : List (α × σ) → F}

theorem value_perm {l r : List α} (hp : l.Perm r)
    (hs : symmetric (fun t => ‖Y t‖)) : value w Y l = value w Y r :=
  run_perm hp hs

#print axioms Endpoint.symmetric
#print axioms Endpoint.run_perm
#print axioms Endpoint.value_perm

end Endpoint
end
