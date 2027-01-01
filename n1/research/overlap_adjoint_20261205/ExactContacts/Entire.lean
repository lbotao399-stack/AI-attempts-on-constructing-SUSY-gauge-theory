import XuGap.WardGramAbsolute
import Mathlib.Analysis.Complex.Liouville

/-!
# The full ordered coefficient along a complex matrix line
-/

noncomputable section
open scoped Matrix ComplexConjugate Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.WardGram
open Filter Topology

namespace ExactContacts.Majorana

variable {N k : ℕ} [NeZero N]

theorem word_entire {A : ℂ → Kernel N} (h : ∀ i j, Differentiable ℂ fun z => A z i j)
    (f : Rows N k) : Differentiable ℂ fun z => orderedWord N k (A z) f := by
  by_cases p : k ≤ N ∧ (N-k)%2 = 0
  · simp only [orderedWord,dif_neg (NeZero.ne N),if_pos p]
    refine Differentiable.div_const (Differentiable.sum fun σ _ => ?_) _
    exact (differentiable_const _).mul (Differentiable.finset_prod fun j _ => h _ _)
  simp only [word_empty_degree _ _ p]
  exact differentiable_const _

omit [NeZero N] in
theorem det_entire {A : ℂ → Kernel N} (h : ∀ i j, Differentiable ℂ fun z => A z i j) :
    Differentiable ℂ fun z => (A z).det := by
  simp only [Matrix.det_apply']
  exact Differentiable.sum fun σ _ => (differentiable_const _).mul
    (Differentiable.finset_prod fun j _ => h _ _)

theorem word_degree (A : Kernel N) (f : Rows N k) (z : ℂ) :
    orderedWord N k (z • A) f = z^((N-k)/2) * orderedWord N k A f := by
  by_cases p : k ≤ N ∧ (N-k)%2 = 0
  · simp only [orderedWord,dif_neg (NeZero.ne N),if_pos p,Matrix.smul_apply,smul_eq_mul,
      Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ←mul_div_assoc,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  simp only [word_empty_degree _ _ p,mul_zero]

end ExactContacts.Majorana
