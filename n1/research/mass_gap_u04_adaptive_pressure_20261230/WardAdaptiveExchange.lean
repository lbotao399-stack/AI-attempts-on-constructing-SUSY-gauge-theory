import XuGap.WardDefectRetain
import XuGap.WardGramRank

/-!
# Balance one omitted factor against its marked counterpart
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardAdaptive

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) (p : ℕ)

theorem exchange {t s L : ℝ} (hs : 0 < s) (h : s^(2*p) = L * t^(2*p))
    (u : Finset I) (i : I) (hi : i ∉ u) :
    monomial A p t u * fraction A p s i =
      monomial A p t (insert i u) * (L * (1 - fraction A p s i)) := by
  have hc : uᶜ = insert i (insert i u)ᶜ := by
    ext j
    by_cases hj : j = i
    · simp [hj,hi]
    simp [hj]
  have he : 1 - fraction A p s i = levels A i ^ p / band A p s i := by
    rw [fraction,sub_div' (band_pos A p s hs i).ne',one_mul,band,add_sub_cancel_right]
  rw [he,fraction,monomial_formula,monomial_formula,Finset.card_insert_of_not_mem hi,pow_succ,
    hc,Finset.prod_insert (by simp),h]
  ring

theorem insert_sum (i : I) (f g : Finset I → ℝ)
    (he : ∀ u, i ∉ u → f u = g (insert i u)) :
    (∑ u : Finset I, if i ∉ u then f u else 0) =
      ∑ u : Finset I, if i ∈ u then g u else 0 := by
  rw [← Finset.sum_filter,← Finset.sum_filter]
  refine Finset.sum_bij' (fun u _ => insert i u) (fun v _ => v.erase i)
    (by intros; simp) (by intros; simp) ?_ ?_ ?_
  · intro u hu
    exact Finset.erase_insert ((Finset.mem_filter.mp hu).2)
  · intro v hv
    exact Finset.insert_erase ((Finset.mem_filter.mp hv).2)
  · intro u hu
    exact he u ((Finset.mem_filter.mp hu).2)

#print axioms XuGap.WardAdaptive.exchange
#print axioms XuGap.WardAdaptive.insert_sum

end XuGap.WardAdaptive
