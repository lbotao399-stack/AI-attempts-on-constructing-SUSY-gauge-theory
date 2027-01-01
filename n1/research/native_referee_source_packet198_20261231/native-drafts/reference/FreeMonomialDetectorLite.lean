import WeylMonomialReadsLite
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Positivity

/-! Coordinate-dual detection of ordered monomials. For even repeated
basis indices there is a nonzero stabilizer cardinal; for distinct
odd basis indices the identity permutation is the unique survivor.
No PBW independence assumption is needed to prove a zero element
from zero coefficients in a canonical finite expansion. -/
noncomputable section
open scoped BigOperators
open WeylMonomialReadsLite
namespace FreeMonomialDetectorLite
variable {r:ℕ}{I:Type*}[DecidableEq I]

def deltaMatch(u v:Fin r→I)(π:Equiv.Perm(Fin r)):ℝ:=
  ∏ i:Fin r,if u i=v(π i) then 1 else 0

theorem deltaMatch_eq {u v:Fin r→I}{π:Equiv.Perm(Fin r)}
    (h:∀i,u i=v(π i)):deltaMatch u v π=1:=by
  simp[deltaMatch,h]

theorem deltaMatch_ne {u v:Fin r→I}{π:Equiv.Perm(Fin r)}
    (h:∃i,u i≠v(π i)):deltaMatch u v π=0:=by
  obtain⟨i,hi⟩:=h
  exact Finset.prod_eq_zero(Finset.mem_univ i)(by simp[hi])

theorem deltaMatch_nonneg(u v:Fin r→I)(π:Equiv.Perm(Fin r)):
    0≤deltaMatch u v π:=by
  apply Finset.prod_nonneg
  intro i _;split<;>norm_num

theorem match_counts(u v:Fin r→I)(π:Equiv.Perm(Fin r))
    (h:∀i,u i=v(π i)):counts u=counts v:=by
  unfold counts
  exact Fintype.sum_equiv π _ _ (fun i=>by rw[h])

theorem deltaMatch_zero_of_counts_ne(u v:Fin r→I)
    (h:counts u≠counts v)(π:Equiv.Perm(Fin r)):deltaMatch u v π=0:=by
  apply deltaMatch_ne
  by_contra! all
  exact h(match_counts u v π all)

def symDelta(u v:Fin r→I):ℝ:=∑ π:Equiv.Perm(Fin r),deltaMatch u v π

def altDelta(u v:Fin r→I):ℝ:=
  ∑ π:Equiv.Perm(Fin r),((π.sign:ℤˣ):ℤ) • deltaMatch u v π

theorem symDelta_diag_pos(u:Fin r→I):0<symDelta u u:=by
  have h:deltaMatch u u 1≤symDelta u u:=Finset.single_le_sum
    (fun π _=>deltaMatch_nonneg _ _ π)(Finset.mem_univ 1)
  rw[deltaMatch_eq(fun i=>rfl)] at h
  exact zero_lt_one.trans_le h

theorem symDelta_off(u v:Fin r→I)(h:counts u≠counts v):
    symDelta u v=0:=by
  exact Finset.sum_eq_zero(fun π _=>deltaMatch_zero_of_counts_ne u v h π)

theorem altDelta_diag(u:Fin r→I)(h:Function.Injective u):altDelta u u=1:=by
  unfold altDelta
  rw[Finset.sum_eq_single 1]
  · simp[deltaMatch]
  · intro π _ hπ
    have hne:∃i,u i≠u(π i):=by
      by_contra! he
      apply hπ
      ext i
      exact (h(he i)).symm
    rw[deltaMatch_ne hne,smul_zero]
  · simp

theorem altDelta_off(u v:Fin r→I)(h:counts u≠counts v):
    altDelta u v=0:=by
  apply Finset.sum_eq_zero;intro π _
  rw[deltaMatch_zero_of_counts_ne u v h,smul_zero]

#print axioms FreeMonomialDetectorLite.symDelta_diag_pos
#print axioms FreeMonomialDetectorLite.symDelta_off
#print axioms FreeMonomialDetectorLite.altDelta_diag
#print axioms FreeMonomialDetectorLite.altDelta_off
end FreeMonomialDetectorLite

namespace FreeMonomialDetectorLite
/-- Each coefficient in a finite canonical roster is zero once all
coordinate-dual sym/alt probes are zero. The result is complex-linear,
although the exact diagonal detection factors are positive real. -/
theorem canonical_coeff_zero {I J Q:Type*}[DecidableEq I][DecidableEq J]
    [Fintype Q][DecidableEq Q] {r s:ℕ}
    (u:Q→Fin r→I)(v:Q→Fin s→J)(c:Q→ℂ)
    (hv:∀q,Function.Injective(v q))
    (distinct:∀q q',q≠q'→counts(u q)≠counts(u q') ∨ counts(v q)≠counts(v q'))
    (hz:∀a:Fin r→I,∀b:Fin s→J,
      ∑ q,c q*(symDelta(u q)a:ℂ)*(altDelta(v q)b:ℂ)=0):
    ∀q,c q=0:=by
  intro q
  have e:=hz(u q)(v q)
  have off:∀q'≠q,c q'*(symDelta(u q')(u q):ℂ)*(altDelta(v q')(v q):ℂ)=0:=by
    intro q' h
    rcases distinct q' q h with h|h
    · rw[symDelta_off _ _ h,Complex.ofReal_zero,mul_zero,zero_mul]
    · rw[altDelta_off _ _ h,Complex.ofReal_zero,mul_zero]
  rw[Finset.sum_eq_single q] at e
  · rw[altDelta_diag _ (hv q),Complex.ofReal_one,mul_one] at e
    exact (mul_eq_zero.mp e).resolve_right (by exact_mod_cast (symDelta_diag_pos(u q)).ne')
  · exact fun q' _ h=>off q' h
  · simp

#print axioms FreeMonomialDetectorLite.canonical_coeff_zero
end FreeMonomialDetectorLite
