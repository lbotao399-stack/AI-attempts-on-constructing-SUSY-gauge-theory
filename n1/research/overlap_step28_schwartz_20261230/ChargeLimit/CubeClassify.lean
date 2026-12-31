import ChargeLimit.CubeSpace
import ChargeLimit.CubeOrbit

/-! Explicit coefficient extraction and uniqueness over the complex
numbers. Neither integer elimination nor a characteristic transfer is
required. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}

lemma value_combo (c : Bool) (z y : ℂ) (μ : Fin 4) (h : r ≠ s) :
    value c (combo c z y) μ r s = if μ = r ∨ μ = s then z-y else z+y := by
  rw [value,reduced,combo_off _ _ _ _ h,Matrix.smul_mul,Matrix.mul_assoc,tri_back,
    Matrix.mul_one,read_proj]

lemma inside_combo (c : Bool) (z y : ℂ) : inside c (combo c z y) = z-y := by
  rw [inside,value_combo _ _ _ _ (by decide),if_pos (Or.inl rfl)]

lemma outside_combo (c : Bool) (z y : ℂ) : outside c (combo c z y) = z+y := by
  rw [outside,value_combo _ _ _ _ (by decide),if_neg (by decide)]

def left (c : Bool) (A : Kernel) := (outside c A + inside c A)/2
def right (c : Bool) (A : Kernel) := (outside c A - inside c A)/2

lemma left_combo (c : Bool) (z y : ℂ) : left c (combo c z y) = z := by
  rw [left,outside_combo,inside_combo]
  ring

lemma right_combo (c : Bool) (z y : ℂ) : right c (combo c z y) = y := by
  rw [right,outside_combo,inside_combo]
  ring

theorem Current.classify (h : Current c A) : combo c (left c A) (right c A) = A := by
  funext μ r s
  by_cases hrs : r = s
  · subst s
    rw [(combo_current _ _ _).zero,h.zero]
  rw [combo_off _ _ _ _ hrs,h.output μ r s,h.cases hrs μ]
  congr 1
  unfold left right
  split <;> ring

theorem unique (h : Current c A) (z y : ℂ) :
    combo c z y = A ↔ z = left c A ∧ y = right c A := by
  constructor
  · rintro rfl
    rw [left_combo,right_combo]
    exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact h.classify

end ChargeLimit.Cube
