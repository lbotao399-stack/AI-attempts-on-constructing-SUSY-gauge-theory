import TargetCellBounds.Torus

/-! Count mesh walls hitting a closed interval, with one extra mesh step for its endpoints. -/

namespace TargetReconstruction.Cells
open Filter Topology Set Board
noncomputable section

variable {k M : ℕ} {h : ℝ} {l u : Fin k → ℝ}

def meshHits (h x y : ℝ) : Finset ℤ := Finset.Icc ⌈x/h⌉ ⌊y/h⌋

def bad (M : ℕ) (h x y : ℝ) : Finset (ZMod M) :=
  (meshHits h x y).image (fun z : ℤ => (z : ZMod M))

theorem hit_bound {x y : ℝ} (hh : 0 < h) (hx : x ≤ y) :
    ((meshHits h x y).card : ℝ) * h ≤ y - x + h := by
  have h1 := Int.le_ceil (x/h)
  have h2 := Int.floor_le (y/h)
  have hi : ⌈x/h⌉ ≤ ⌊y/h⌋ + 1 := by
    rw [Int.ceil_le,Int.cast_add,Int.cast_one]
    exact (div_le_div_of_nonneg_right hx hh.le).trans (Int.lt_floor_add_one _).le
  have hc := Int.card_Icc_of_le _ _ hi
  have he : ((meshHits h x y).card : ℝ) = (⌊y/h⌋ : ℝ) + 1 - (⌈x/h⌉ : ℝ) := by
    unfold meshHits
    exact_mod_cast hc
  rw [he]
  linarith [(le_div_iff₀ hh).mp h2,(div_le_iff₀ hh).mp h1]

theorem bad_bound (M : ℕ) {x y : ℝ} (hh : 0 < h) (hx : x ≤ y) :
    ((bad M h x y).card : ℝ) * h ≤ y - x + h := by
  have e : (bad M h x y).card ≤ (meshHits h x y).card := Finset.card_image_le
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e) hh.le).trans (hit_bound hh hx)

theorem bad_of_hit (M : ℕ) [NeZero M] (j : ZMod M) (z : ℤ)
    {x y : ℝ} (hh : 0 < h) (h₁ : x ≤ j.val*h + (M:ℝ)*h*z)
    (h₂ : j.val*h + (M:ℝ)*h*z ≤ y) : j ∈ bad M h x y := by
  refine Finset.mem_image.mpr ⟨(j.val : ℤ) + M*z,?_,?_⟩
  · rw [meshHits,Finset.mem_Icc,Int.ceil_le,Int.le_floor,div_le_iff₀ hh,le_div_iff₀ hh]
    push_cast
    constructor <;> linarith
  · simp

end
end TargetReconstruction.Cells
