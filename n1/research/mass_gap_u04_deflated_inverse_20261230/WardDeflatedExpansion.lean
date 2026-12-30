import XuGap.WardDeflatedResponse

/-!
# A positive expansion and its slot-counted companion
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (x : I → ℝ)

omit [Fintype I] [DecidableEq I] in
theorem scaled_item (u : Finset I) (t : ℝ) :
    item (t • x) u = t^u.card * item x u := by
  simp [item,Finset.prod_mul_distrib]

theorem series_all (t : ℝ) :
    series x t = ∑ u : Finset I, item (t • x) u := by
  have hu : (Finset.univ : Finset I).powerset = Finset.univ := by ext; simp
  have h (i : I) : line x t i = (t • x) i + 1 := add_comm _ _
  simp only [series,h]
  rw [Finset.prod_add,hu]
  simp [item]

theorem polynomial_sum (t : ℝ) :
    series x t = ∑ u : Finset I, t^u.card * item x u := by
  rw [series_all]
  simp_rw [scaled_item]

theorem slots_sum (hx : ∀ i, 0 ≤ x i) :
    (∑ u : Finset I, item x u) * (∑ i, x i * (1+x i)⁻¹) =
      ∑ u : Finset I, item x u * (u.card:ℝ) := by
  let a := fun i => x i * (1+x i)⁻¹
  let b := fun i => (1+x i)⁻¹
  have he (u : Finset I) : (u.card:ℝ) = (∑ i ∈ u, a i) + ∑ i ∈ u, b i := by
    rw [← Finset.sum_add_distrib]
    have hi (i : I) : a i + b i = 1 := by
      have hn : 0 < 1+x i := add_pos_of_pos_of_nonneg zero_lt_one (hx i)
      unfold a b
      field_simp
      exact add_comm _ _
    simp [hi]
  have hm (u : Finset I) :
      item x u * (∑ i, x i * (1+x i)⁻¹) =
      item x u * (∑ i ∈ u, a i) + item x u * ∑ i ∈ uᶜ, x i * b i := by
    rw [← mul_add,← Finset.sum_add_sum_compl u]
  rw [Finset.sum_mul]
  simp_rw [hm,he,mul_add]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  exact congrArg (_ + ·) (incidence x (fun _ i => b i))

#print axioms XuGap.WardDeflated.scaled_item
#print axioms XuGap.WardDeflated.series_all
#print axioms XuGap.WardDeflated.polynomial_sum
#print axioms XuGap.WardDeflated.slots_sum

end XuGap.WardDeflated
