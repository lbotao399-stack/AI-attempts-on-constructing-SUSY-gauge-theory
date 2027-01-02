import AxialSupply.Slice

/-! Two finite involutions count the reference slices and the repeated line prices with their exact multiplicities. -/
namespace XuGap.AxialSupply
noncomputable section
open scoped BigOperators

open Function (update)
variable {p : ℕ}

def swapRoot (j : Fin 4) (z : Box p × Box p) : Box p × Box p :=
  (update z.1 j (z.2 j),update z.2 j (z.1 j))

def swapSite (j : Fin 4) (z : Box p × Fin p) : Box p × Fin p :=
  (update z.1 j z.2,z.1 j)

theorem twice_root (j : Fin 4) : Function.Involutive (swapRoot (p:=p) j) := by
  intro z
  simp [swapRoot]

theorem twice_site (j : Fin 4) : Function.Involutive (swapSite (p:=p) j) := by
  intro z
  simp [swapSite]

theorem count_root (j : Fin 4) (f : Box p → Box p → ℝ)
    (hf : ∀ a x t, f (update a j t) x = f a x) :
    (∑ a, ∑ x : Box p, f a (update x j (a j))) = ∑ a, ∑ x, f a x := by
  rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
  apply Fintype.sum_equiv ((twice_root j).toPerm _)
  intro z
  exact (hf z.1 _ (z.2 j)).symm

theorem count_site (j : Fin 4) (f : Box p → ℝ) :
    (∑ x : Box p, ∑ t, f (update x j t)) = (p:ℝ) * ∑ x, f x := by
  calc
    _ = ∑ x, ∑ _ : Fin p, f x := by
      rw [← Fintype.sum_prod_type',← Fintype.sum_prod_type']
      apply Fintype.sum_equiv ((twice_site j).toPerm _)
      intro z
      rfl
    _ = _ := by simp [Finset.mul_sum]

end
end XuGap.AxialSupply
#print axioms XuGap.AxialSupply.swapRoot
#print axioms XuGap.AxialSupply.swapSite
#print axioms XuGap.AxialSupply.twice_root
#print axioms XuGap.AxialSupply.twice_site
#print axioms XuGap.AxialSupply.count_root
#print axioms XuGap.AxialSupply.count_site
