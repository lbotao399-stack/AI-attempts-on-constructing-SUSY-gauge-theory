import CanonicalBlocks.Representatives

/-! The weighted sum of the actual finite list counts both half contacts and their multiplicities. Any base at least one paying the single and double reads suffices. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys

variable {F : Type}

def price (v : ℝ) (t : ℂ × List (F × Bool)) := ‖t.1‖ * v^t.2.length
def mass (v : ℝ) (w : series F) := (w.map (price v)).sum

theorem mass_nonneg (v : ℝ) (hv : 0 ≤ v) (w : series F) : 0 ≤ mass v w := by
  induction w with
  | nil => exact le_rfl
  | cons t w ih =>
    change 0 ≤ price v t + mass v w
    exact add_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hv _)) ih

theorem price_join (v : ℝ) (z : ℂ) (a b : ℂ × List (F × Bool)) :
    price v (join z a b) = ‖z‖ * price v b * price v a := by
  simp only [price,join,List.length_append,norm_mul,pow_add]
  ring

theorem mass_combine (v : ℝ) (z : ℂ) (u w : series F) :
    mass v (combine z u w) = ‖z‖ * mass v u * mass v w := by
  induction w with
  | nil => simp [mass,combine]
  | cons t w ih =>
    have e : mass v (u.map (fun a => join z a t)) = ‖z‖ * price v t * mass v u := by
      simp only [mass,List.map_map,Function.comp_def,price_join,List.sum_map_mul_left]
    change mass v (u.map (fun a => join z a t) ++ combine z u w) =
      ‖z‖ * mass v u * (price v t + mass v w)
    rw [show ∀ x y : series F, mass v (x++y) = mass v x + mass v y from
      fun x y => by simp only [mass,List.map_append,List.sum_append],e,ih]
    ring

open Normal
variable {v r : ℝ} (hv : 0 ≤ v) (one : 1 ≤ r) (single : v ≤ r) (pair : v^2 + 1/2 ≤ r^2)

include single pair in
theorem mode_price (i : F) (k : Normal) :
    mass v (terms i k) ≤ r^(orientations k).length := by
  cases k <;> simp [mass,terms,price,orientations]
  all_goals first | exact single | norm_num at *; linarith only [pair]

include one single pair in
theorem mode_total (i : F) (w : List Bool) :
    mass v (terms i (normal w)) ≤ r^w.length := by
  by_cases e : normal w = zero
  · rw [e]
    exact pow_nonneg (zero_le_one.trans one) _
  exact (mode_price single pair i (normal w)).trans
    (pow_le_pow_right₀ one (orientation_order w e).1.length_le)

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.price
#print axioms XuGap.CanonicalBlocks.mass
#print axioms XuGap.CanonicalBlocks.mass_nonneg
#print axioms XuGap.CanonicalBlocks.price_join
#print axioms XuGap.CanonicalBlocks.mass_combine
#print axioms XuGap.CanonicalBlocks.mode_price
#print axioms XuGap.CanonicalBlocks.mode_total
