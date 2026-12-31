import WindowJets.Marked

/-! Retain one small factor through ordered Leibniz differentiation and through each of the crossing rows of a principal compression. -/
namespace XuGap.WindowJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {t D B P Q : ℝ} {f g : E → ℝ}

theorem marked.mul (p : marked K u t D P f) (q : marked K u t B Q g) :
    marked K u t (D+B) (P*Q) (fun x => f x * g x) := by
  refine ⟨KernelJets.multiply p.plain q.plain,fun k lo hi => ?_⟩
  have top : (k : WithTop ℕ∞) ≤ K := by exact_mod_cast hi
  refine (norm_iteratedFDeriv_mul_le p.plain.1 q.plain.1 u top).trans ?_
  rw [add_pow,Finset.sum_mul]
  refine Finset.sum_le_sum fun i h => ?_
  have bk := Nat.le_of_lt_succ (Finset.mem_range.mp h)
  by_cases e : i = 0
  · have a := p.plain.2 i (bk.trans hi)
    have b := q.active (k-i) (by omega) (by omega)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (k.choose i))) b
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans a))).trans_eq (by ring)
  have a := p.active i (by omega) (bk.trans hi)
  have b := q.plain.2 (k-i) (by omega)
  exact (mul_le_mul (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (k.choose i))) b
    (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans a))).trans_eq (by ring)

theorem add (p : marked K u t D P f) (q : marked K u t D Q g) :
    marked K u t D (P+Q) (fun x => f x + g x) := by
  refine ⟨KernelJets.sum_two p.plain q.plain,fun i lo hi => ?_⟩
  have hn : (i : WithTop ℕ∞) ≤ K := by exact_mod_cast hi
  rw [show (fun x => f x+g x) = f+g from rfl,
    iteratedFDeriv_add (p.plain.1.of_le hn) (q.plain.1.of_le hn),Pi.add_apply]
  exact (norm_add_le _ _).trans ((add_le_add (p.active i lo hi)
    (q.active i lo hi)).trans_eq (by ring))

theorem total {ι : Type} [Fintype ι] (f : ι → E → ℝ) (p : ι → ℝ)
    (h : ∀ i, marked K u t D (p i) (f i)) :
    marked K u t D (∑ i, p i) (fun v => ∑ i, f i v) := by
  refine ⟨KernelJets.finite f p (fun i => (h i).plain),fun k lo hi => ?_⟩
  have hn : (k : WithTop ℕ∞) ≤ K := by exact_mod_cast hi
  rw [iteratedFDeriv_fun_sum_apply (f := f)
    (fun i _ => ((h i).plain.1.of_le hn).contDiffAt),Finset.mul_sum,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (h i).active k lo hi)

end
end XuGap.WindowJets
#print axioms XuGap.WindowJets.marked.mul
#print axioms XuGap.WindowJets.add
#print axioms XuGap.WindowJets.total
