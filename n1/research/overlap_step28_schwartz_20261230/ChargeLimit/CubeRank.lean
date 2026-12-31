import ChargeLimit.CubeClassify

/-! The rotation solution space has complex dimension two for each
output chirality, with explicit basis and coordinate functionals. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}

def expand (c : Bool) : (ℂ × ℂ) ≃ₗ[ℂ] space c where
  toFun p := ⟨combo c p.1 p.2,combo_current c p.1 p.2⟩
  invFun A := ⟨left c A.val,right c A.val⟩
  left_inv p := by
    change (left c (combo c p.1 p.2),right c (combo c p.1 p.2)) = p
    rw [left_combo,right_combo]
  right_inv A := Subtype.ext (Current.classify A.property)
  map_add' p q := by
    apply Subtype.ext
    change combo c (p.1 + q.1) (p.2 + q.2) = combo c p.1 p.2 + combo c q.1 q.2
    simp only [combo,add_smul]
    abel
  map_smul' a p := by
    apply Subtype.ext
    change combo c (a * p.1) (a * p.2) = a • combo c p.1 p.2
    simp only [combo,smul_add,mul_smul]

theorem dimension (c : Bool) : Module.finrank ℂ (space c) = 2 := by
  rw [← (expand c).finrank_eq,Module.finrank_prod]
  simp

lemma combo_S (c : Bool) : combo c 1 0 = S c := by simp [combo]
lemma combo_T (c : Bool) : combo c 0 1 = T c := by simp [combo]
lemma combo_zero (c : Bool) : combo c 0 0 = 0 := by simp [combo]

theorem independent (c : Bool) (z y : ℂ) : combo c z y = 0 ↔ z = 0 ∧ y = 0 := by
  constructor
  · intro h
    have he : combo c z y = combo c 0 0 := h.trans (combo_zero c).symm
    simpa only [left_combo,right_combo] using (unique (combo_current c 0 0) z y).mp he
  rintro ⟨rfl,rfl⟩
  exact combo_zero c

lemma S_ne (c : Bool) : S c ≠ 0 := by
  rw [← combo_S,Ne,independent]
  simp

lemma T_ne (c : Bool) : T c ≠ 0 := by
  rw [← combo_T,Ne,independent]
  simp

end ChargeLimit.Cube
