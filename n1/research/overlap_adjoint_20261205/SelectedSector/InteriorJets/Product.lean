import InteriorJets.Binomial

/-! The summed derivative of a product of independently selected factors costs the power of the sum of their rates. Order zero contributes one, including for an empty word. -/
namespace XuGap.InteriorJets
noncomputable section
open scoped BigOperators

open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} (x : E)
    {n : ℕ} {I : Fin n → Type} [∀ i, Fintype (I i)]
    (f : ∀ i, I i → E → ℝ) (A : Fin n → ℝ)
    (df : ∀ i j, ContDiff ℝ K (f i j))
    (bd : ∀ i k, k ≤ K → ∑ j, ‖iteratedFDeriv ℝ k (f i j) x‖ ≤ A i ^ k)

include df bd in
theorem products (k : ℕ) (hk : k ≤ K) :
    (∑ u : ∀ i, I i, ‖iteratedFDeriv ℝ k (fun z => ∏ i, f i (u i) z) x‖) ≤
      (∑ i, A i)^k := by
  induction n generalizing k with
  | zero =>
    by_cases e : k = 0
    · subst k
      simp [norm_iteratedFDeriv_zero]
    · simp [iteratedFDeriv_const_of_ne e,zero_pow e]
  | succ n ih =>
    let J := fun i : Fin n => I i.succ
    let g := fun (u : ∀ i, J i) z => ∏ i : Fin n, f i.succ (u i) z
    have dg (u) : ContDiff ℝ K (g u) :=
      contDiff_prod fun i _ => df i.succ (u i)
    have bound (m) (hm : m ≤ K) :
        ∑ u, ‖iteratedFDeriv ℝ m (g u) x‖ ≤ (∑ i : Fin n, A i.succ)^m * 1 := by
      rw [mul_one]
      exact ih (fun i => f i.succ) (fun i => A i.succ)
        (fun i => df i.succ) (fun i => bd i.succ) m hm
    have a := combine x (f 0) g (df 0) dg (bd 0) bound k hk
    rw [mul_one] at a
    rw [← Equiv.sum_comp (Fin.consEquiv I),Fintype.sum_prod_type,Fin.sum_univ_succ]
    simp only [Fin.prod_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    exact a

end
end XuGap.InteriorJets
#print axioms XuGap.InteriorJets.products
