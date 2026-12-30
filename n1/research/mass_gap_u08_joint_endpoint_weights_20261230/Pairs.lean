import Endpoint.Expand

/-! A bound on each individual pair controls all placements of its partner. -/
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

theorem shuffle (u v : σ → ℝ) (h g : σ → σ → ℝ) (X : ℝ) :
    ∑ i, u i * (∑ j, v j * (h i j * X + g i j)) =
      (∑ i, u i * ∑ j, v j * h i j) * X + ∑ j, v j * ∑ i, u i * g i j := by
  simp only [mul_add,sum_add_distrib]
  congr 1
  · simp only [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_assoc,sum_mul]
    simp only [mul_assoc]
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem cross_cons (hw : ∀ x i, 0 ≤ w x i) (x : α) (l : List α) :
    crossing b w Y a (x::l) ≤ line b w a x * value w Y l +
      ∑ j, w x j * crossing b w (fun u => Y ((x,j)::u)) a l := by
  simp only [crossing,line,run]
  refine le_trans ?_ (le_of_eq (shuffle (w a) (w x)
    (fun i j => ‖b (a,i) (x,j)‖)
    (fun i j => run w l (fun r => ‖cross b (a,i) r (fun u => Y ((x,j)::u))‖))
    (value w Y l)))
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (peel hw x l i j) (hw x j)) (hw a i)

theorem cross_bound (hw : ∀ x i, 0 ≤ w x i)
    (h : ∀ x, line b w a x ≤ B) (l : List α) :
    crossing b w Y a l ≤ B * removeSum l (value w Y) := by
  induction l generalizing Y with
  | nil => simp [crossing,run,cross,removeSum]
  | cons x l ih =>
    refine (cross_cons hw x l).trans ?_
    rw [removeSum,mul_add]
    refine add_le_add (mul_le_mul_of_nonneg_right (h x) (value_pos hw _ _)) ?_
    refine (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
      (ih (Y:=fun u => Y ((x,j)::u))) (hw x j))).trans_eq ?_
    simp_rw [mul_left_comm (w x _) B]
    rw [← mul_sum, remove_scale]
    simp only [value_cons]

#print axioms Endpoint.shuffle
#print axioms Endpoint.cross_cons
#print axioms Endpoint.cross_bound

end Endpoint
end
