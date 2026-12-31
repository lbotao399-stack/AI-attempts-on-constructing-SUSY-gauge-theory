import Guarded.Tensor

/-! Choose one branch per ordered occurrence. The product weights sum to one even if several positions have identical tensor data. -/
namespace XuGap.Guarded
noncomputable section
open scoped BigOperators

variable {T J Seed Ω : Type}
    (blocked : Seed → Finset T) {n : ℕ} (g : Fin n → Record T J)
    (inner rare : J → Ω → ℝ) (x : Ω)
    (hi : ∀ j, inner j x ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ j, rare j x ∈ Set.Icc (0:ℝ) 1)
    (inside : ∀ j, rare j x ≠ 0 → inner j x = 1)

abbrev picks := ∀ i, branches (g i)

def weight (b : picks g) := ∏ i, branch blocked (g i) inner rare x (b i)

include hi hr in
theorem weight_nonneg (b : picks g) : 0 ≤ weight blocked g inner rare x b :=
  Finset.prod_nonneg fun _ _ => branch_nonneg _ _ _ _ _ hi hr _

include inside in
theorem weight_total : ∑ b, weight blocked g inner rare x b = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun i => branch blocked (g i) inner rare x)]
  exact Finset.prod_eq_one fun _ _ => branch_total _ _ _ _ _ inside

variable {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] (v : M)

def part (b : picks g) := weight blocked g inner rare x b • v

include inside in
theorem join : ∑ b, part blocked g inner rare x v b = v := by
  unfold part
  rw [← Finset.sum_smul,weight_total blocked g inner rare x inside,one_smul]

include hi hr in
theorem part_norm (b : picks g) : ‖part blocked g inner rare x v b‖ =
    weight blocked g inner rare x b * ‖v‖ := by
  rw [part,norm_smul,Real.norm_of_nonneg (weight_nonneg _ _ _ _ _ hi hr _)]

include hi hr inside in
theorem isometry : ∑ b, ‖part blocked g inner rare x v b‖ = ‖v‖ := by
  simp only [part_norm blocked g inner rare x hi hr,← Finset.sum_mul,
    weight_total blocked g inner rare x inside,one_mul]

end
end XuGap.Guarded
#print axioms XuGap.Guarded.picks
#print axioms XuGap.Guarded.weight
#print axioms XuGap.Guarded.weight_nonneg
#print axioms XuGap.Guarded.weight_total
#print axioms XuGap.Guarded.part
#print axioms XuGap.Guarded.join
#print axioms XuGap.Guarded.part_norm
#print axioms XuGap.Guarded.isometry
