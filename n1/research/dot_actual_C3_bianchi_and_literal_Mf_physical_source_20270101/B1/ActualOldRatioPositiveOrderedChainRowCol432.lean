import ActualOldRatioPositiveOrderedChainMatrix432

/-! Positive row and column bounds for the complete literal
original arbitrary-list ratio degree pre-sum. Both absolute
directions needed when endpoints coincide or are shared.
No volume factor; no numerical cancellation. Source-only. -/
namespace Step17Source.Occupied.Marked
open scoped Matrix BigOperators
open Matrix
noncomputable section
variable {G:Type}[Fintype G][DecidableEq G]
variable (A E:Matrix G G ℝ)
local notation "AA"=>actualOldRatioAbsMatrix432 A
local notation "EE"=>actualOldRatioAbsMatrix432 E
local notation "P" n=>EE^n*AA

theorem actualOldRatioPositiveOrderedMatrixNonneg432(n:ℕ)(i j:G):0≤(P n) i j:=by
  rw [←actualOldRatioPositiveOrderedChainMatrix432]
  exact Finset.sum_nonneg (fun f _=>actualOldRatioPositiveOrderedChainNonneg432 A E i j (List.ofFn f))

variable (e c:ℝ)(he:0≤e)(hc:0≤c)
variable (hEr:∀i,(∑j:G,EE i j)≤e)(hEc:∀j,(∑i:G,EE i j)≤e)
variable (hAr:∀i,(∑j:G,AA i j)≤c)(hAc:∀j,(∑i:G,AA i j)≤c)

theorem actualOldRatioPositiveOrderedRow432(n:ℕ)(i:G):
    (∑j:G,(P n) i j)≤e^n*c:=by
  induction n generalizing i with
  | zero=>simpa using hAr i
  | succ n ih=>
    simp only [pow_succ',Matrix.mul_assoc,Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [←Finset.mul_sum]
    calc
      _≤∑k:G,EE i k*(e^n*c):=
        Finset.sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (ih k) (abs_nonneg _))
      _=(∑k:G,EE i k)*(e^n*c):=by rw [Finset.sum_mul]
      _≤e*(e^n*c):=mul_le_mul_of_nonneg_right (hEr i) (by positivity)
      _=e^(n+1)*c:=by rw [pow_succ'];ring

theorem actualOldRatioPositiveOrderedColumn432(n:ℕ)(j:G):
    (∑i:G,(P n) i j)≤e^n*c:=by
  induction n generalizing j with
  | zero=>simpa using hAc j
  | succ n ih=>
    simp only [pow_succ',Matrix.mul_assoc,Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [←Finset.sum_mul]
    calc
      _≤∑k:G,e*(P n) k j:=
        Finset.sum_le_sum (fun k _=>mul_le_mul_of_nonneg_right (hEc k)
          (actualOldRatioPositiveOrderedMatrixNonneg432 A E n k j))
      _=e*(∑k:G,(P n) k j):=by rw [Finset.mul_sum]
      _≤e*(e^n*c):=mul_le_mul_of_nonneg_left (ih j) he
      _=e^(n+1)*c:=by rw [pow_succ'];ring

variable {I:Type}[Fintype I][DecidableEq I](loc:I↪G)

theorem actualOldRatioPositiveOrderedEndpointRow432(n:ℕ)(i:I):
    (∑j:I,∑f:Fin n→G,|actualRatioChain A E (loc i) (loc j) (List.ofFn f)|)≤e^n*c:=by
  simp_rw [actualOldRatioOriginalAbsoluteFullDegree432]
  calc
    _=∑j∈Finset.univ.map loc,(P n) (loc i) j:=by rw [Finset.sum_map];rfl
    _≤∑j:G,(P n) (loc i) j:=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _=>
        actualOldRatioPositiveOrderedMatrixNonneg432 A E n (loc i) j)
    _≤_:=actualOldRatioPositiveOrderedRow432 A E e c he hc hEr hAr n (loc i)

theorem actualOldRatioPositiveOrderedEndpointColumn432(n:ℕ)(j:I):
    (∑i:I,∑f:Fin n→G,|actualRatioChain A E (loc i) (loc j) (List.ofFn f)|)≤e^n*c:=by
  simp_rw [actualOldRatioOriginalAbsoluteFullDegree432]
  calc
    _=∑i∈Finset.univ.map loc,(P n) i (loc j):=by rw [Finset.sum_map];rfl
    _≤∑i:G,(P n) i (loc j):=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>
        actualOldRatioPositiveOrderedMatrixNonneg432 A E n i (loc j))
    _≤_:=actualOldRatioPositiveOrderedColumn432 A E e c he hc hEc hAc n (loc j)

end
end Step17Source.Occupied.Marked
