import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! A numbered external slot within one dependent leaf roster is
pinned without flattening or merging equal labels. This is used for
the actual C3 degree-two leaf and remaining degree-one leaves. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {R:Type}[Fintype R][DecidableEq R]
variable {S:R→Type}[∀r,Fintype (S r)][∀r,DecidableEq (S r)]
theorem rawTopNativeDependentPinnedProductSum432(s:R)(P:S s→Prop)[DecidablePred P]
    (f:∀t:R,S t→ℝ):
    (∑q:(∀t:R,S t),if P (q s) then ∏t:R,f t (q t) else 0)=
      (∑q:S s,if P q then f s q else 0)*
      (∏t∈(Finset.univ:Finset R).erase s,∑q:S t,f t q):=by
  classical
  let W:=fun (t:R)(q:S t)=>if h:t=s then (if P (h ▸ q) then f t q else 0) else f t q
  have h(q:∀t:R,S t):(if P (q s) then ∏t:R,f t (q t) else 0)=∏t:R,W t (q t):=by
    by_cases hq:P (q s)
    · rw [if_pos hq]
      apply Finset.prod_congr rfl
      intro t _
      by_cases ht:t=s
      · subst t;simp [W,hq]
      · simp [W,ht]
    · rw [if_neg hq]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [W,hq])
  simp_rw [h,←Fintype.prod_sum]
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
  congr 1
  · simp [W]
  · apply Finset.prod_congr rfl
    intro t ht
    simp [W,(Finset.mem_erase.mp ht).1]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeDependentPinnedProductSum432
