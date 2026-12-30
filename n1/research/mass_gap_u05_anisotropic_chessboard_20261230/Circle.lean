import Mathlib

/-! A reflection circle with an even number of strips. No power of two is needed. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {α β : Type*} {H : ℕ} {J : α → α} {T : α → β}
variable {L : List α → ℝ}
def mirror (J : α → α) (u : List α) : List α := (u.map J).reverse

theorem mirror_size (J : α → α) (u : List α) : (mirror J u).length = u.length := by
  simp [mirror]

theorem mirror_join (J : α → α) (u v : List α) :
    mirror J (u ++ v) = mirror J v ++ mirror J u := by
  simp [mirror]

theorem mirror_map (h : ∀ a, T (J a) = T a) (u : List α) :
    (mirror J u).map T = (u.map T).reverse := by
  simp [mirror, List.map_map, Function.comp_def, h]

structure Circle (H : ℕ) (J : α → α) (L : List α → ℝ) : Prop where
  pos : ∀ u, u.length = 2*H → 0 ≤ L u
  rotate : ∀ u v, u.length + v.length = 2*H → L (u ++ v) = L (v ++ u)
  fold : ∀ u v, u.length = H → v.length = H →
    L (u ++ v) ^ 2 ≤ L (u ++ mirror J u) * L (mirror J v ++ v)

def Maximum (H : ℕ) (L : List α → ℝ) (m : ℝ) : Prop :=
  ∀ w, w.length = 2*H → L w ≤ m

theorem maximal_circle [Finite α] (L : List α → ℝ) {w : List α} (h : w.length = 2*H) :
    ∃ u, u.length = 2*H ∧ Maximum H L (L u) := by
  classical
  let s := List.finite_length_eq α (2*H)
  obtain ⟨u, hu, ha⟩ := Finset.exists_max_image s.toFinset L
    ⟨w, s.mem_toFinset.mpr h⟩
  exact ⟨u, s.mem_toFinset.mp hu, fun a ha' => ha a (s.mem_toFinset.mpr ha')⟩

theorem Circle.first_half (h : Circle H J L) {m : ℝ} (p : 0 < m) (b : Maximum H L m)
    {u v : List α} (hu : u.length = H) (hv : v.length = H) (a : L (u ++ v) = m) :
    L (u ++ mirror J u) = m := by
  have c := h.fold u v hu hv
  rw [a, pow_two] at c
  have e : (u ++ mirror J u).length = 2*H := by simp [hu, mirror_size, two_mul]
  have f : (mirror J v ++ v).length = 2*H := by simp [hv, mirror_size, two_mul]
  have z := c.trans (mul_le_mul_of_nonneg_left (b _ f) (h.pos _ e))
  exact le_antisymm (b _ e) (le_of_mul_le_mul_right z p)

#print axioms StripBound.mirror
#print axioms StripBound.mirror_size
#print axioms StripBound.mirror_join
#print axioms StripBound.mirror_map
#print axioms StripBound.Circle
#print axioms StripBound.Maximum
#print axioms StripBound.maximal_circle
#print axioms StripBound.Circle.first_half

end StripBound
end
