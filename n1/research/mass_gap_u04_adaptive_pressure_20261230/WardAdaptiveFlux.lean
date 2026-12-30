import XuGap.WardAdaptiveExchange

/-!
# The effective count as an exact weighted sum of subset sizes
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardAdaptive

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (p : ℕ)

theorem one_flux {t s L : ℝ} (hs : 0 < s) (h : s^(2*p) = L * t^(2*p))
    (f : ℕ → ℝ) (i : I) :
    fraction A p s i * (∑ u : Finset I, monomial A p t u * f u.card) =
      ∑ u : Finset I, monomial A p t u *
        (if i ∈ u then fraction A p s i * f u.card +
          L * (1 - fraction A p s i) * f (u.card-1) else 0) := by
  let w := monomial A p t
  let a := fraction A p s i
  have x := insert_sum i (fun u => w u * a * f u.card)
    (fun u => w u * (L * (1-a)) * f (u.card-1)) (by
      intro u hu
      dsimp only [w,a]
      rw [Finset.card_insert_of_not_mem hu,Nat.add_sub_cancel,exchange A p hs h u i hu])
  rw [Finset.mul_sum]
  refine calc
    _ = (∑ u : Finset I, if i ∈ u then w u * a * f u.card else 0) +
        (∑ u : Finset I, if i ∉ u then w u * a * f u.card else 0) := ?_
    _ = _ := ?_
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    change a * (w u * _) = _
    by_cases hi : i ∈ u <;> simp [hi] <;> ring
  · rw [x,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hi : i ∈ u <;> simp only [hi,if_true,if_false,mul_zero,add_zero]
    change w u * a * _ + w u * (L * (1-a)) * _ = w u * (a * _ + L * (1-a) * _)
    ring

theorem flux {t s L : ℝ} (hs : 0 < s) (h : s^(2*p) = L * t^(2*p)) (f : ℕ → ℝ) :
    count A p s * (∑ u : Finset I, monomial A p t u * f u.card) =
      ∑ u : Finset I, monomial A p t u * ∑ i ∈ u,
        (fraction A p s i * f u.card + L * (1 - fraction A p s i) * f (u.card-1)) := by
  rw [count,Finset.sum_mul]
  simp_rw [one_flux A p hs h f]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum,← Finset.sum_filter]
  simp

#print axioms XuGap.WardAdaptive.one_flux
#print axioms XuGap.WardAdaptive.flux

end XuGap.WardAdaptive
