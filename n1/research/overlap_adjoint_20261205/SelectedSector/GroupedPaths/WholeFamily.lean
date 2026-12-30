import GroupedPaths.TransferWord

/-! An arbitrary family of input words may share a field and a single transfer. The input coefficients can already contain signed products and cancellations. A finite partial price suffices for unconditional summability over the input family. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators

variable {I Y : Type} [Fintype Y] (F : I → Y → ℂ) (a : I → ℂ)
    (b : I → ℝ) {B : ℝ}
    (cost : ∀ i, ∑ y, ‖F i y‖ ≤ b i)
    (price : ∀ u : Finset I, ∑ i ∈ u, ‖a i‖ * b i ≤ B)

include cost price in
theorem family_mass :
    Summable (fun i => ∑ y, ‖a i * F i y‖) ∧
    (∑' i, ∑ y, ‖a i * F i y‖) ≤ B := by
  have nn : 0 ≤ (fun i => ∑ y, ‖a i * F i y‖) :=
    fun _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have bd (u : Finset I) : ∑ i ∈ u, ∑ y, ‖a i * F i y‖ ≤ B := by
    refine (Finset.sum_le_sum (fun i _ => ?_)).trans (price u)
    simp only [norm_mul, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (cost i) (norm_nonneg _)
  exact ⟨summable_of_sum_le nn bd, Real.tsum_le_of_sum_le nn bd⟩

include cost price in
theorem family_total :
    (∀ y, Summable (fun i => a i * F i y)) ∧
    (∑ y, ‖∑' i, a i * F i y‖) ≤ B := by
  obtain ⟨sm, hp⟩ := family_mass F a b cost price
  have s (y : Y) : Summable (fun i => a i * F i y) :=
    Summable.of_norm_bounded sm (fun i =>
      Finset.single_le_sum (f := fun y => ‖a i * F i y‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ y))
  rw [Summable.tsum_finsetSum (f := fun y i => ‖a i * F i y‖)
    (fun y _ => (s y).norm)] at hp
  exact ⟨s, (Finset.sum_le_sum (fun y _ => norm_tsum_le_tsum_norm (s y).norm)).trans hp⟩

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.family_mass
#print axioms XuGap.GroupedPaths.family_total
