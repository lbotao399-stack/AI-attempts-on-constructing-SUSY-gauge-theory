import KernelJets.Size

/-! Real product and finite sum estimates on coefficient functions at one parameter value. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {A P Q : ℝ}

theorem multiply {f g : E → ℝ} (hf : priced K u A P f)
    (hg : priced K u B Q g) : priced K u (A+B) (P*Q) (fun u => f u * g u) := by
  refine ⟨hf.1.mul hg.1,fun m hm => ?_⟩
  have hn : (m : WithTop ℕ∞) ≤ K := by exact_mod_cast hm
  refine (norm_iteratedFDeriv_mul_le hf.1 hg.1 u hn).trans ?_
  rw [add_pow,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have h := hf.2 i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hm)
  have g' := hg.2 (m-i) ((Nat.sub_le _ _).trans hm)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (m.choose i))) g'
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans h))).trans_eq
    (by ring)

theorem relax {f : E → F} (hf : priced K u A P f) (ha : 0 ≤ A) (h : A ≤ B)
    (hp : 0 ≤ P) (hq : P ≤ Q) : priced K u B Q f := by
  refine ⟨hf.1,fun m hm => (hf.2 _ hm).trans ?_⟩
  exact mul_le_mul (pow_le_pow_left₀ ha h _) hq hp (pow_nonneg (ha.trans h) _)

theorem finite {ι : Type} [Fintype ι] (f : ι → E → F) (p : ι → ℝ)
    (h : ∀ i, priced K u D (p i) (f i)) :
    priced K u D (∑ i, p i) (fun v => ∑ i, f i v) := by
  refine ⟨ContDiff.sum (fun i _ => (h i).1),fun k hk => ?_⟩
  have hn : (k : WithTop ℕ∞) ≤ K := by exact_mod_cast hk
  rw [iteratedFDeriv_fun_sum_apply (f := f)
    (fun i _ => ((h i).1.of_le hn).contDiffAt),Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (h i).2 _ hk)

theorem uniform_sum {ι : Type} [Fintype ι] (f : ι → E → F)
    (h : ∀ i, priced K u D P (f i)) :
    priced K u D (Fintype.card ι*P) (fun v => ∑ i, f i v) := by
  simpa using finite f (fun _ => P) h

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.multiply
#print axioms XuGap.KernelJets.relax
#print axioms XuGap.KernelJets.finite
#print axioms XuGap.KernelJets.uniform_sum
