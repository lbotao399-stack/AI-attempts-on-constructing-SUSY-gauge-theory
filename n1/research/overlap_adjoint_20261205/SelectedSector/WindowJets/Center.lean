import WindowJets.Product

/-! The centered factor vanishes at the evaluation point. An order k product needs inverse derivatives through k minus one only. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {t D B P Q : ℝ} {f g : E → ℝ}

theorem centered (p : marked K u t D P f) (ht : 0 ≤ t) :
    priced K u D (t*P) (fun w => f u - f w) := by
  refine ⟨contDiff_const.sub p.plain.1,fun k hi => ?_⟩
  by_cases h : k = 0
  · subst k
    simpa only [norm_iteratedFDeriv_zero,pow_zero,one_mul,sub_self,norm_zero] using mul_nonneg ht p.nn
  have hn : (k : WithTop ℕ∞) ≤ K := by exact_mod_cast hi
  rw [show (fun w => f u - f w) = (fun _ => f u) - f from rfl,
    iteratedFDeriv_sub contDiff_const (p.plain.1.of_le hn),Pi.sub_apply,
    iteratedFDeriv_const_of_ne h,Pi.zero_apply,zero_sub,norm_neg]
  exact p.active k (by omega) hi

theorem vanishing (p : priced (K+1) u D P f) (zero : f u = 0)
    (q : priced K u B Q g) (dg : ContDiff ℝ (K+1 : ℕ) g) (hb : 0 ≤ B) :
    priced (K+1) u (D+B) (P*Q) (fun w => f w * g w) := by
  refine ⟨p.1.mul dg,fun k hi => ?_⟩
  have top : (k : WithTop ℕ∞) ≤ ((K+1:ℕ) : WithTop ℕ∞) := by exact_mod_cast hi
  refine (norm_iteratedFDeriv_mul_le p.1 dg u top).trans ?_
  rw [add_pow,Finset.sum_mul]
  refine Finset.sum_le_sum fun i h => ?_
  have bk := Nat.le_of_lt_succ (Finset.mem_range.mp h)
  by_cases e : i = 0
  · subst i
    rw [norm_iteratedFDeriv_zero,zero,norm_zero,mul_zero,zero_mul]
    have hp := (norm_nonneg _).trans (cost p)
    have hq := (norm_nonneg _).trans (cost q)
    positivity
  have a := p.2 i (bk.trans hi)
  have b := q.2 (k-i) (by omega)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (k.choose i))) b
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans a))).trans_eq (by ring)

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.centered
#print axioms XuGap.WindowJets.vanishing
