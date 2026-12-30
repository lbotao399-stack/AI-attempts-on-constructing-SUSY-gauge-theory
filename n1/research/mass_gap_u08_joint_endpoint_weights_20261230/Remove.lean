import Endpoint.Lift

/-! Sum once for each possible partner of the first position, including repeated labels. -/
noncomputable section
namespace Endpoint
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Finset
variable {α σ : Type} [Fintype σ] {w : α → σ → ℝ}

def removeSum : List α → (List α → ℝ) → ℝ
  | [], _ => 0
  | b :: l, f => f l + removeSum l (fun r => f (b::r))

theorem remove_scale (l : List α) (b : σ → ℝ) (f : σ → List α → ℝ) :
    ∑ i, b i * removeSum l (f i) =
      removeSum l (fun r => ∑ i, b i * f i r) := by
  induction l generalizing f with
  | nil => simp [removeSum]
  | cons a l ih =>
    simp only [removeSum,mul_add,sum_add_distrib]
    exact congrArg (_ + ·) (ih (fun i r => f i (a::r)))

theorem remove_bound (l : List α) (f : List α → ℝ) (c : ℝ)
    (h : ∀ u b v, l = u ++ b :: v → f (u ++ v) ≤ c) :
    removeSum l f ≤ l.length * c := by
  induction l generalizing f with
  | nil => simp [removeSum]
  | cons a l ih =>
    have r := ih (fun u => f (a::u)) (fun u b v e => h (a::u) b v (by simp [e]))
    rw [removeSum,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ c]
    exact add_le_add (h [] a l rfl) r

#print axioms Endpoint.removeSum
#print axioms Endpoint.remove_scale
#print axioms Endpoint.remove_bound

end Endpoint
end
