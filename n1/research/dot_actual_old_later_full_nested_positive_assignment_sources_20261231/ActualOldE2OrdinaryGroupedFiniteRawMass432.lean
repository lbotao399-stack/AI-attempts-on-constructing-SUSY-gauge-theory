import ActualOldE2WholeRootedOrdinaryStrikeMass432

/-! Actual fully positive finite ordinary E2 row and ordered
three-letter mark mass before Wick, same old physical h.
Fixed degree truncation only, then same uniform summable
rooted budget at k fixed, no independent lattice-volume
count from charge or local source. Source-only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]{k:ℕ}

def actualOldE2OrdinaryRootFiniteBudget432(k J:ℕ):ℝ:=
  4*144*(k:ℝ)*(∑j∈Finset.range (J+1),actualOldRootedRotorDegreeBudget432 k j)

theorem actualOldE2RowFiniteRawMass432
    (hk:0<k)(β h t:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)
    (U:Config n)(x:Site n)(α:Fin 2)(ν:Fin 4)(a:Fin 3)(b:Fin 2)(J:ℕ):
    (∑j∈Finset.range (J+1),∑r:Fin k,
      ∑mid:Fin (j+1)→Site n,∑w:Site n,∑i:OldFermionFiber,
      h*‖actualOldEquationPathCoeff β h t U x α
        (.e2Row ν a b (w,i) (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩))‖)≤
      (2/(β*t))*actualOldE2OrdinaryRootFiniteBudget432 k J:=by
  classical
  have hPoint:∀j:ℕ,∀r:Fin k,∀mid:Fin (j+1)→Site n,∀w:Site n,∀i:OldFermionFiber,
      ‖actualOldTrueGroupedDPathSiteStrike U x ν a x w
        (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩) (originalMinusIndex b,a) i‖≤
      ∑v:Site n,∑i':OldFermionFiber,
      ‖actualOldTrueGroupedDPathSiteStrike U x ν a v w
        (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩) i' i‖:=by
    intro j r mid w i
    exact (Finset.single_le_sum (fun i' _=>norm_nonneg _) (Finset.mem_univ (originalMinusIndex b,a))).trans
      (Finset.single_le_sum (fun v _=>Finset.sum_nonneg fun i' _=>norm_nonneg _)
        (Finset.mem_univ x))
  calc
    _≤∑j∈Finset.range (J+1),∑r:Fin k,
      ∑mid:Fin (j+1)→Site n,∑w:Site n,∑i:OldFermionFiber,
        (2/(β*t))*‖actualOldTrueGroupedDPathSiteStrike U x ν a x w
        (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩) (originalMinusIndex b,a) i‖:=
      Finset.sum_le_sum fun j _=>Finset.sum_le_sum fun r _=>
        Finset.sum_le_sum fun mid _=>Finset.sum_le_sum fun w _=>Finset.sum_le_sum fun i _=>
        actualOldE2RowRawWeightedPoint432 β h t hβ hh ht U x α ν a b (w,i) ⟨(j,r),mid⟩
    _≤(2/(β*t))*(∑j∈Finset.range (J+1),∑r:Fin k,
      ∑mid:Fin (j+1)→Site n,∑w:Site n,∑i:OldFermionFiber,
      ∑v:Site n,∑i':OldFermionFiber,
      ‖actualOldTrueGroupedDPathSiteStrike U x ν a v w
        (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩) i' i‖):=by
      simp_rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _=>Finset.sum_le_sum fun r _=>
        Finset.sum_le_sum fun mid _=>Finset.sum_le_sum fun w _=>Finset.sum_le_sum fun i _=>
        mul_le_mul_of_nonneg_left (hPoint j r mid w i) (by positivity)
    _≤_:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      -- Move v before mid, i' before i. Each true finite set
      -- remains exactly the same; no label discarded.
      calc
        _=∑j∈Finset.range (J+1),∑r:Fin k,
          ∑v:Site n,∑mid:Fin (j+1)→Site n,∑w:Site n,
          ∑i':OldFermionFiber,∑i:OldFermionFiber,
        ‖actualOldTrueGroupedDPathSiteStrike U x ν a v w
          (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩) i' i‖:=by
          simp only [Finset.sum_comm]
        _≤_:=actualOldRootedSiteStrikeAllFiberFiniteTotal432 hk U x ν a J

/-- One fixed LOCAL output i=(x,ifib). The full actual
internal charge partner sum equals one exactly and the
remaining both endpoints and both fibers are the genuine
rooted physical strike cost. If desired sum ifib over the
12 actual local fibers (or only true charge branch subset),
never over arbitrary output site x. -/
theorem actualOldE2TripleFiniteRawMass432
    (hk:0<k)(β h t:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)
    (U:Config n)(x:Site n)(α:Fin 2)(ν:Fin 4)(ifib:OldFermionFiber)(J:ℕ):
    (∑a∈Finset.range (J+1),∑r:Fin k,
      ∑v:Site n,∑mid:Fin (a+1)→Site n,∑w:Site n,
      ∑l:OldFermionFiber,∑q:OldFermionFiber,∑j:Slot n,
      h^3*‖actualOldEquationPathCoeff β h t U x α
        (.e2Triple ν (x,ifib) j (v,l) (w,q)
          (actualOldFullGroupedDegreeDecode432 ⟨(a,r),mid⟩))‖)≤
      (h^2/(β*t))*actualOldE2OrdinaryRootFiniteBudget432 k J:=by
  classical
  calc
    _≤∑a∈Finset.range (J+1),∑r:Fin k,
      ∑v:Site n,∑mid:Fin (a+1)→Site n,∑w:Site n,
      ∑l:OldFermionFiber,∑q:OldFermionFiber,
      (h^2/(β*t))*‖actualOldTrueGroupedDPathSiteStrike U x ν ifib.2 v w
        (actualOldFullGroupedDegreeDecode432 ⟨(a,r),mid⟩) l q‖:=
      Finset.sum_le_sum fun a _=>Finset.sum_le_sum fun r _=>
        Finset.sum_le_sum fun v _=>Finset.sum_le_sum fun mid _=>Finset.sum_le_sum fun w _=>
          Finset.sum_le_sum fun l _=>Finset.sum_le_sum fun q _=>
            actualOldE2TripleChargeSum432 β h t hβ hh ht U x α ν (x,ifib) (v,l) (w,q) ⟨(a,r),mid⟩
    _≤_:=by
      simp_rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (actualOldRootedSiteStrikeAllFiberFiniteTotal432 hk U x ν ifib.2 J) (by positivity)

end
end XuGap.ActualMicroscopicRowsU01
