import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Quantitative source receiver for a genuine original aligned
coarse-to-fine response at every level. Summable losses give a bounded
price; O(1/k) losses give polynomial price rather than exponential.
No estimate on the original physical per-step matrix is inferred. -/
noncomputable section
namespace XuGap.ActualStationaryResponseProduct948
open scoped BigOperators

theorem response_product_exp (D η:ℕ→ℝ) (b:ℝ)
    (hb:0≤b) (hD:∀ j,0≤D j) (hη:∀ j,0≤η j)
    (hstep:∀ j,D (j+1)≤b*(1+η j)*D j) (N:ℕ):
    D N≤D 0*b^N*Real.exp (∑ j∈Finset.range N,η j):=by
  induction N with
  | zero=>simp
  | succ N ih=>
    have h1:0≤b*(1+η N):=mul_nonneg hb (by linarith [hη N])
    have h2:1+η N≤Real.exp (η N):=by simpa only [add_comm] using Real.add_one_le_exp (η N)
    calc
      D (N+1)≤b*(1+η N)*D N:=hstep N
      _≤b*(1+η N)*(D 0*b^N*Real.exp (∑ j∈Finset.range N,η j)):=
        mul_le_mul_of_nonneg_left ih h1
      _≤b*Real.exp (η N)*(D 0*b^N*Real.exp (∑ j∈Finset.range N,η j)):=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hb) (by have h0:=hD 0; positivity)
      _=_:=by rw [pow_succ,Finset.sum_range_succ,Real.exp_add];ring

theorem response_product_bounded (D η:ℕ→ℝ) (b C:ℝ)
    (hb:0≤b) (hD:∀ j,0≤D j) (hη:∀ j,0≤η j)
    (hstep:∀ j,D (j+1)≤b*(1+η j)*D j)
    (hbudget:∀ N,∑ j∈Finset.range N,η j≤C) (N:ℕ):
    D N≤Real.exp C*D 0*b^N:=by
  have h:=response_product_exp D η b hb hD hη hstep N
  calc
    _≤D 0*b^N*Real.exp (∑ j∈Finset.range N,η j):=h
    _≤D 0*b^N*Real.exp C:=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hbudget N)) (mul_nonneg (hD 0) (pow_nonneg hb _))
    _=_:=by ring

end XuGap.ActualStationaryResponseProduct948
end
#print axioms XuGap.ActualStationaryResponseProduct948.response_product_exp
#print axioms XuGap.ActualStationaryResponseProduct948.response_product_bounded

