import KernelJets.Size

/-! A scalar postcomposition at a fixed argument. The loss depends only on its derivatives at that argument and the order, independent of the matrix or field dimension. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

def expense (K : ℕ) (g : F → G) (y : F) :=
  1 + (K.factorial:ℝ) * ∑ i ∈ Finset.range (K+1), ‖iteratedFDeriv ℝ i g y‖

theorem expense_one (K : ℕ) (g : F → G) (y : F) : 1 ≤ expense K g y :=
  le_add_of_nonneg_right (by positivity)

theorem compose {g : F → G} {y : F} {s : Set F} (hs : IsOpen s) (hg : ContDiffOn ℝ K g s)
    (val : ‖g y‖ ≤ 1) (hd : 0 ≤ D) (f : E → F) (atY : f u = y)
    (dom : ∀ w, f w ∈ s) (hf : ContDiff ℝ K f)
    (b : ∀ i, 1 ≤ i → i ≤ K → ‖iteratedFDeriv ℝ i f u‖ ≤ D^i) :
    priced K u (expense K g y * D) 1 (g ∘ f) := by
  refine ⟨hg.comp_contDiff hf dom,fun k hk => ?_⟩
  rw [mul_one]
  by_cases zero : k = 0
  · subst k
    rw [norm_iteratedFDeriv_zero,Function.comp_apply,atY,pow_zero]
    exact val
  let c := ∑ i ∈ Finset.range (K+1), ‖iteratedFDeriv ℝ i g y‖
  have bound (i : ℕ) (hi : i ≤ k) : ‖iteratedFDerivWithin ℝ i g s (f u)‖ ≤ c := by
    rw [iteratedFDerivWithin_of_isOpen i hs (dom u),atY]
    exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i g y‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
  have hn : (k : WithTop ℕ∞) ≤ K := by exact_mod_cast hk
  have ht : Set.range f ⊆ s := Set.range_subset_iff.mpr dom
  refine (norm_iteratedFDeriv_comp_le' ht hs.uniqueDiffOn hg hf hn u bound
    (fun i hi le => b i hi (le.trans hk))).trans ?_
  rw [mul_pow]
  have nn : 0 ≤ c := by unfold c; positivity
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hd _)
  refine le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hk)) nn) ?_
  exact positive_power (by positivity) (by omega)

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.expense
#print axioms XuGap.KernelJets.expense_one
#print axioms XuGap.KernelJets.compose
