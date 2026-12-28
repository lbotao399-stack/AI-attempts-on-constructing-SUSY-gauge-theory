import XuGap.OrderedSlots

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Separating linear source slots and ordered quadratic pairs
-/

abbrev Kernel (N : ℕ) := Matrix (Fin N) (Fin N) ℂ
abbrev Row (N : ℕ) := Fin N → ℂ
abbrev Rows (N k : ℕ) := Fin k → Row N

variable {N k r : ℕ} [NeZero N] (A : Kernel N) (f : Rows N k)

def singles (f : Rows N k) (i : Fin N → Fin N) :=
  ∏ a, f a (i (posAt N a.val))

def pairs (A : Kernel N) (k r : ℕ) (i : Fin N → Fin N) :=
  ∏ j : Fin r, A (i (first N k j)) (i (second N k j))

def integrand (A : Kernel N) (r : ℕ) (f : Rows N k) (i : Fin N → Fin N) :=
  singles f i * pairs A k r i

def factor (r : ℕ) : ℂ := 2^r * (r.factorial : ℂ)

theorem factor_ne (r : ℕ) : factor r ≠ 0 := by
  unfold factor
  exact mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r))

theorem factor_next (r : ℕ) : factor (r+1) = (r+1 : ℂ) * (2 * factor r) := by
  simp only [factor,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem ordered_balance (h : k + 2*r = N) :
    orderedWord N k A f = alternate (integrand A r f) / factor r := by
  have e : (N-k)/2 = r := by omega
  have t : k ≤ N ∧ (N-k)%2 = 0 := by omega
  simp only [orderedWord,dif_neg (NeZero.ne N),if_pos t]
  rw [← e]
  simp only [alternate,integrand,singles,pairs,first,second,posAt,orientation,factor,mul_assoc]

theorem alternate_balance (h : k + 2*r = N) :
    alternate (integrand A r f) = orderedWord N k A f * factor r := by
  rw [ordered_balance A f h,div_mul_cancel₀ _ (factor_ne r)]

theorem singles_update (h : k + 2*r = N) (j : Fin k) (b : Fin N) (u : Row N)
    (i : Fin N → Fin N) :
    u (i (posAt N j.val)) * singles f (Function.update i (posAt N j.val) b) =
      f j b * singles (Function.update f j u) i := by
  let g (a : Fin k) := f a (i (posAt N a.val))
  have e : singles f (Function.update i (posAt N j.val) b) =
      ∏ a, Function.update g j (f j b) a := by
    apply prod_congr rfl
    intro a _
    by_cases t : a = j
    · subst a
      simp
    rw [Function.update_of_ne ((prefix_injective h).ne t),Function.update_of_ne t]
  have d : singles (Function.update f j u) i =
      ∏ a, Function.update g j (u (i (posAt N j.val))) a := by
    apply prod_congr rfl
    intro a _
    by_cases t : a = j
    · subst a
      simp
    rw [Function.update_of_ne t,Function.update_of_ne t]
  rw [e,d,prod_update_of_mem (mem_univ j),prod_update_of_mem (mem_univ j)]
  ring

theorem pairs_update (h : k + 2*r = N) (j : Fin k) (b : Fin N)
    (i : Fin N → Fin N) :
    pairs A k r (Function.update i (posAt N j.val) b) = pairs A k r i := by
  apply prod_congr rfl
  intro a _
  rw [Function.update_of_ne (prefix_first h j a).symm,
      Function.update_of_ne (prefix_second h j a).symm]

def insertion (A : Kernel N) (r : ℕ) (f : Rows N k) (b : Fin N) (u : Row N)
    (a : Fin N) (i : Fin N → Fin N) :=
  u (i a) * integrand A r f (Function.update i a b)

theorem prefix_contraction (h : k + 2*r = N) (j : Fin k) (b : Fin N) (u : Row N) :
    alternate (insertion A r f b u (posAt N j.val)) =
      f j b * alternate (integrand A r (Function.update f j u)) := by
  unfold alternate
  rw [mul_sum]
  apply sum_congr rfl
  intro π _
  unfold insertion integrand
  rw [pairs_update A h j,← mul_assoc (u _),singles_update f h j b u π]
  ring

#print axioms XuGap.OriginalMeasure.factor_ne
#print axioms XuGap.OriginalMeasure.factor_next
#print axioms XuGap.OriginalMeasure.ordered_balance
#print axioms XuGap.OriginalMeasure.alternate_balance
#print axioms XuGap.OriginalMeasure.singles_update
#print axioms XuGap.OriginalMeasure.pairs_update
#print axioms XuGap.OriginalMeasure.prefix_contraction

end XuGap.OriginalMeasure
