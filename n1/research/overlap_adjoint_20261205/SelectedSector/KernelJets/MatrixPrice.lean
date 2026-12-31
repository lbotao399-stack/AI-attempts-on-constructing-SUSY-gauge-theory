import KernelJets.RealCost

/-! Entry estimates in each orientation pay for products against the complete vectors. The row budget can be localized to the actual sparse stencil. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} {u : E} {D P L T : ℝ}
variable {I J : Type} [Fintype I] [Fintype J]

def byRows (N : ℕ) (u : E) (D P : ℝ) (M : E → Matrix I J ℝ) : Prop :=
  ∀ i, ∃ weight : J → ℝ, (∑ j, weight j) ≤ P ∧
    ∀ j, priced N u D (weight j) (fun w => M w i j)

structure Both (N : ℕ) (u : E) (D P : ℝ) (M : E → Matrix I J ℝ) : Prop where
  forward : byRows N u D P M
  backward : byRows N u D P (fun w => (M w)ᵀ)

omit [Fintype I] in
theorem read_matrix {M : E → Matrix I J ℝ} (r : byRows N u D P M) {f : E → J → ℝ}
    (h : ∀ j, priced N u L T (fun w => f w j)) (hd : 0 ≤ D) (hl : 0 ≤ L) (ht : 0 ≤ T) (i : I) :
    priced N u (D+L) (P*T) (fun w => (M w *ᵥ f w) i) := by
  obtain ⟨p,b,a⟩ := r i
  have t := finite (fun j w => M w i j * f w j) (fun j => p j*T)
    (fun j => multiply (a j) (h j))
  rw [← Finset.sum_mul] at t
  have nn : 0 ≤ (∑ j, p j)*T := by
    simpa only [pow_zero,one_mul] using
      (norm_nonneg _).trans (t.2 0 (Nat.zero_le _))
  exact relax t (by positivity) le_rfl nn (mul_le_mul_of_nonneg_right b ht)

omit [Fintype I] in
theorem sparse {M : E → Matrix I J ℝ} (s : I → Finset J)
    (hd : 0 ≤ D) (size : ∀ i, ((s i).card:ℝ)*T ≤ P)
    (inside : ∀ i j, j ∈ s i → priced N u D T (fun w => M w i j))
    (outside : ∀ i j, j ∉ s i → ∀ w, M w i j = 0) :
    byRows N u D P M := by
  classical
  intro i
  refine ⟨fun j => if j ∈ s i then T else 0,?_,fun j => ?_⟩
  · simpa only [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.sum_const,nsmul_eq_mul] using size i
  by_cases e : j ∈ s i
  · simpa only [if_pos e] using inside i j e
  simp_rw [if_neg e,outside i j e]
  simpa using upgrade (constant N u (0:ℝ)) le_rfl hd

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.byRows
#print axioms XuGap.KernelJets.Both
#print axioms XuGap.KernelJets.read_matrix
#print axioms XuGap.KernelJets.sparse
