import SeedBudget.Paired

/-! A normalized likelihood is a density against the existing uniform alphabet. Empty fibers never receive a conditional probability. -/
namespace XuGap.SeedBudget
noncomputable section
open scoped BigOperators

variable {J : Type} [Fintype J] [Nonempty J]

structure Density (J : Type) [Fintype J] where
  read : J → ℝ
  positive : ∀ i, 0 ≤ read i
  total : ∑ i, read i = (Fintype.card J:ℝ)

omit [Nonempty J] in
theorem Density.bound (d : Density J) (i : J) :
    d.read i ≤ (Fintype.card J:ℝ) := by
  rw [← d.total]
  exact Finset.single_le_sum (fun j _ => d.positive j) (Finset.mem_univ i)

def minimizing (J : Type) [Fintype J] : Density J where
  read _ := 1
  positive _ := zero_le_one
  total := by simp

def fallback (s : Finset J) (hs : s.Nonempty) : Density J where
  read i := by classical exact if i ∈ s then (Fintype.card J:ℝ)/s.card else 0
  positive i := by classical split <;> positivity
  total := by
    classical
    have hn : 0 < (s.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hs
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.sum_const,nsmul_eq_mul]
    field_simp

def sampled (prob : J → ℝ) (hp : ∀ i, 0 ≤ prob i) (ht : ∑ i, prob i = 1) :
    Density J where
  read i := Fintype.card J * prob i
  positive i := mul_nonneg (Nat.cast_nonneg _) (hp i)
  total := by rw [← Finset.mul_sum,ht,mul_one]

theorem reference {I : Type} [Fintype I] [DecidableEq I] (d : I → Density J) :
    (∑ a : I → J, ∏ i, (d i).read (a i)) / Fintype.card (I → J) = (1:ℝ) := by
  rw [← Fintype.prod_sum (fun i j => (d i).read j)]
  simp only [Density.total,Finset.prod_const,Finset.card_univ,Fintype.card_fun,Nat.cast_pow]
  exact div_self (by positivity)

end
end XuGap.SeedBudget
#print axioms XuGap.SeedBudget.Density
#print axioms XuGap.SeedBudget.Density.bound
#print axioms XuGap.SeedBudget.minimizing
#print axioms XuGap.SeedBudget.fallback
#print axioms XuGap.SeedBudget.sampled
#print axioms XuGap.SeedBudget.reference
