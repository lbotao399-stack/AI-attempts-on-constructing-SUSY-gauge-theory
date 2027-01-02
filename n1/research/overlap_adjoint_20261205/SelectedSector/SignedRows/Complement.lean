import SignedRows.SquarePaths
import GroupedPaths.PathBlocks

/-! The complementary contraction is determined by the same signed expansion. The unit path costs exactly one on its diagonal. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths
variable {I J K : Type} {a b c : ℝ}

variable [Fintype I] [Fintype J] {Ω : Type} {α : ℝ}

theorem squareBoth.increase {M : Matrix I J ℝ} (h : squareBoth M a) (ha : 0 ≤ a) (ab : a ≤ b) :
    squareBoth M b :=
  ⟨fun i => (h.1 i).trans (pow_le_pow_left₀ ha ab 2),
   fun j => (h.2 j).trans (pow_le_pow_left₀ ha ab 2)⟩

variable [DecidableEq I]

theorem unit_square : squareBoth (1 : Matrix I I ℝ) 1 := by
  have h : squareRows (1 : Matrix I I ℝ) 1 := by
    intro i
    simp [Matrix.one_apply, ite_pow]
  exact ⟨h, by simpa using h⟩

theorem complement (M : Paths Ω α I I) (ha : 0 ≤ α) (hb : 1 ≤ b) (h : squareBoth M.price b) :
    ∃ Mc : Paths Ω α I I, squareBoth M.price (2*b) ∧ squareBoth Mc.price (2*b) ∧
      ∀ x, Mc.read x = 1 - M.read x := by
  have hb' := zero_le_one.trans hb
  refine ⟨Paths.unit.add (M.scale (-1)), h.increase hb' (by linarith),?_,fun x => ?_⟩
  · rw [Paths.add_price, Paths.unit_price, Paths.scale_price, norm_neg, norm_one, one_smul]
    exact (unit_square.increase zero_le_one hb).add h
  · rw [Paths.add_read _ _ ha, Paths.unit_read, Paths.scale_read _ _ ha, neg_one_smul, sub_eq_add_neg]

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.squareBoth.increase
#print axioms XuGap.SignedRows.unit_square
#print axioms XuGap.SignedRows.complement
