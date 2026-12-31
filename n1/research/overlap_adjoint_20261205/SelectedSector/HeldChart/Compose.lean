import HeldChart.Damping

/-! Derivative bounds for an arbitrary varying field, with no number of links in the constant. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open WickJets
open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : ℕ} {x : E} {t D C : ℝ} {f : E → F} {l : F → G}

theorem contract (p : priced K x D C f) (L : F →L[ℝ] G) (h : ‖L‖ ≤ 1) :
    priced K x D C (L ∘ f) := by
  refine ⟨L.contDiff.comp p.1,fun k hk => ?_⟩
  have hn : (k : WithTop ℕ∞) ≤ K := by exact_mod_cast hk
  exact (L.norm_iteratedFDeriv_comp_left p.1.contDiffAt hn).trans
    ((mul_le_of_le_one_left (norm_nonneg _) h).trans (p.2 k hk))

theorem composition {H : E → F →L[ℝ] G} {V : E → E →L[ℝ] F} {A B : ℝ}
    (p : priced K x D A H) (q : priced K x D B V) :
    priced K x (D+D) (A*B) (fun w => (H w).comp (V w)) := by
  refine ⟨p.1.clm_comp q.1,fun k hk => ?_⟩
  have hn : (k : WithTop ℕ∞) ≤ K := by exact_mod_cast hk
  refine ((ContinuousLinearMap.compL ℝ E F G).norm_iteratedFDeriv_le_of_bilinear_of_le_one
    p.1 q.1 x hn (ContinuousLinearMap.norm_compL_le ℝ E F G)).trans ?_
  rw [add_pow,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := p.2 i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hk)
  have h' := q.2 (k-i) ((Nat.sub_le _ _).trans hk)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (k.choose i))) h'
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans h))).trans_eq (by ring)

theorem speed.post (p : speed K x t D f) (ht : 0 ≤ t) (lt : t ≤ 1)
    (hd : 0 ≤ D) (hl : ContDiff ℝ K l) (hc : 0 ≤ C)
    (h : ∀ i ≤ K, ‖iteratedFDeriv ℝ i l (f x)‖ ≤ C) :
    speed K x t ((2+(K.factorial:ℝ)*C)*D) (l ∘ f) := by
  refine ⟨hl.comp p.1,fun k hk le => ?_⟩
  cases K with
  | zero => omega
  | succ K =>
    cases k with
    | zero => omega
    | succ k =>
      have e : fderiv ℝ (l ∘ f) = fun w => (fderiv ℝ l (f w)).comp (fderiv ℝ f w) := by
        funext w
        exact fderiv_comp _ (hl.differentiable (by simp) _) (p.1.differentiable (by simp) _)
      rw [← norm_iteratedFDeriv_fderiv,e]
      have b := composition (p.compose_gradient lt hd hl hc h) p.gradient
      have hK : (K.factorial:ℝ) ≤ (K+1).factorial := Nat.cast_le.mpr (Nat.factorial_le (by omega))
      refine (b.2 k (by omega)).trans ?_
      rw [pow_succ,show (D+D)^k*((K.factorial:ℝ)*C*(t*D)) =
        t*((D+D)^k*((K.factorial:ℝ)*C*D)) by ring]
      apply mul_le_mul_of_nonneg_left _ ht
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact pow_le_pow_left₀ (by positivity) (by nlinarith [mul_nonneg (mul_nonneg
          (Nat.cast_nonneg (α := ℝ) (K+1).factorial) hc) hd]) _
      · exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hK hc).trans
          (le_add_of_nonneg_left (by norm_num))) hd

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.contract
#print axioms XuGap.HeldChart.composition
#print axioms XuGap.HeldChart.speed.post
