import ToVTInput

/-! Tensor products of normalized compact tests are probability profiles
on configuration space for the product Lebesgue measure used by GoT. -/
noncomputable section
open Set Filter Topology MeasureTheory
open GoT
namespace OSInsertion
variable {n : ℕ} {C : Set (Fin n → E4)} {h : Fin n → Test}

theorem tensor_bump (a : Ordinary C h) : Bump C (tensor h) := by
  refine ⟨?_,fun y => Finset.prod_nonneg fun i _ => ((a.1 i).2.1 (y i)).1,a.2,?_⟩
  · apply continuous_finset_prod
    intro i _
    exact Complex.continuous_re.comp ((h i).continuous.comp (continuous_apply i))
  have u (i : Fin n) : ∫ y, (h i y).re = 1 := by
    have e := integral_re (show Integrable (h i) from (h i).integrable)
    rw [(a.1 i).2.2] at e
    exact e.trans (by simp)
  unfold tensor
  rw [integral_fintype_prod_eq_prod (Fin n) (E := fun _ => E4) (fun i y => (h i y).re)]
  simp only [u,Finset.prod_const_one]

theorem tensor_near {x y : Fin n → E4} {δ : ℝ} (d : 0 ≤ δ)
    (s : ∀ i, tsupport (h i) ⊆ Metric.closedBall (x i) δ)
    (a : tensor h y ≠ 0) : dist y x ≤ δ := by
  apply (dist_pi_le_iff d).mpr
  intro i
  have nz : (h i (y i)).re ≠ 0 := Finset.prod_ne_zero_iff.mp a i (Finset.mem_univ _)
  have hy : h i (y i) ≠ 0 := fun e => nz (by rw [e,Complex.zero_re])
  exact Metric.mem_closedBall.mp (s i (subset_tsupport _ hy))

theorem shrinking_tensor {x : Fin n → E4} {f : Fin n → ℕ → Test}
    (cx : x ∈ C) (a : ∀ i, ShrinksTo (x i) (f i))
    (t : ∀ j, Ordinary C (fun i => f i j)) :
    Localized C x (fun j => tensor fun i => f i j) := by
  refine ⟨cx,fun j => tensor_bump (t j),?_⟩
  intro ε e
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds e)]
    with j hj y hy
  exact (tensor_near (x := x) (δ := 1 / ((j : ℝ) + 1)) (by positivity)
    (fun i => (a i j).2.2) hy).trans_lt hj

#print axioms OSInsertion.tensor_bump
#print axioms OSInsertion.tensor_near
#print axioms OSInsertion.shrinking_tensor
end OSInsertion
