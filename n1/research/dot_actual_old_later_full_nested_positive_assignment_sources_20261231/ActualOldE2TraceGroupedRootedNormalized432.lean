import ActualOldGroupedRootedRotorFullTotal432
import ActualOldEquationRawPathTerms

/-! Actual E2 trace singleton coefficient, true rooted finite
grouped roster with one physical beta,h,t source scale. No
sum of an unrestricted diagonal bound over all lattice sites.
This is the scalar coefficient before common startup density
and physical field-order phase. Actual same physical rotor
and held backward adjoint are retained. Source-only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]
variable {k:ℕ}

theorem actualOldGroupedSymmetricTracePointPrice432
    (U:Config n)(x:Site n)(ν:Fin 4)(a:Fin 3)
    (q:Slot n)(d:ActualOldFullGroupedDegreeLabel432 n k)
    (hAd:∀b:Fin 3, ‖(adjColor (U (retreat x ν,ν))⁻¹ a b:ℂ)‖≤1):
    ‖actualOldTrueGroupedDPathSiteStrike U x ν a q.1 q.1
      (actualOldFullGroupedDegreeDecode432 d) q.2 q.2‖≤
      actualOldRootedRotorPrice432 U (x,ν) a q.1 q.1 d+
        ∑b:Fin 3,actualOldRootedRotorPrice432 U (retreat x ν,ν) b q.1 q.1 d:=by
  unfold actualOldTrueGroupedDPathSiteStrike actualOldGroupedDPathSiteStrike
  refine (norm_add_le _ _).trans (add_le_add
    (actualOldRootedRotorDStrikeBound432 U (x,ν) a q.1 q.1 q.2 q.2 d) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _=>?_ )
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hAd b)).trans
    (actualOldRootedRotorDStrikeBound432 U (retreat x ν,ν) b q.1 q.1 q.2 q.2 d)

/-- Actual forward plus three held color components, genuine
twelve finite spin/color diagonals. The positive rooted
budget is summed before every signed trace coefficient. -/
theorem actualOldGroupedSymmetricTraceFinite432
    (hk:0<k)(U:Config n)(x:Site n)(ν:Fin 4)(a:Fin 3)(J:ℕ)
    (hAd:∀b:Fin 3, ‖(adjColor (U (retreat x ν,ν))⁻¹ a b:ℂ)‖≤1):
    (∑j∈Finset.range (J+1),∑r:Fin k,
      ∑v:Site n,∑mid:Fin (j+1)→Site n,∑i:OldFermionFiber,
        ‖actualOldTrueGroupedDPathSiteStrike U x ν a v v
          (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩) i i‖)≤
      4*12*(k:ℝ)*(∑j∈Finset.range (J+1),actualOldRootedRotorDegreeBudget432 k j):=by
  classical
  let C:ℝ:=12*(k:ℝ)*(∑j∈Finset.range (J+1),actualOldRootedRotorDegreeBudget432 k j)
  have hPoint:∀j:ℕ,∀r:Fin k,∀v:Site n,∀mid:Fin (j+1)→Site n,∀i:OldFermionFiber,
      ‖actualOldTrueGroupedDPathSiteStrike U x ν a v v
        (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩) i i‖≤
      ‖actualOldGroupedDPathStrike (actualOldGroupedCutoff k) U (x,ν) a v v
        (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩) i i‖+
        ∑b:Fin 3,‖actualOldGroupedDPathStrike (actualOldGroupedCutoff k) U (retreat x ν,ν) b v v
          (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩) i i‖:=by
    intro j r v mid i
    unfold actualOldTrueGroupedDPathSiteStrike actualOldGroupedDPathSiteStrike
    refine (norm_add_le _ _).trans (add_le_add_left ((norm_sum_le _ _).trans ?_) _)
    apply Finset.sum_le_sum
    intro b _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hAd b)
  calc
    _≤∑j∈Finset.range (J+1),∑r:Fin k,∑v:Site n,
      ∑mid:Fin (j+1)→Site n,∑i:OldFermionFiber,
      (‖actualOldGroupedDPathStrike (actualOldGroupedCutoff k) U (x,ν) a v v
        (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩) i i‖+
        ∑b:Fin 3,‖actualOldGroupedDPathStrike (actualOldGroupedCutoff k) U (retreat x ν,ν) b v v
          (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩) i i‖):=
      Finset.sum_le_sum fun j _=>Finset.sum_le_sum fun r _=>
      Finset.sum_le_sum fun v _=>Finset.sum_le_sum fun mid _=>Finset.sum_le_sum fun i _=>
      hPoint j r v mid i
    _≤C+∑b:Fin 3,C:=by
      simp_rw [Finset.sum_add_distrib]
      rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)]
      -- The finite b sum commutes with every degree-dependent
      -- finite roster; move it outside before the true one-e
      -- direct aggregate. Actual native telescope only.
      refine add_le_add (actualOldRootedRotorTraceFiniteTotal432 hk U (x,ν) a J) ?_
      calc
        _=∑b:Fin 3,∑j∈Finset.range (J+1),∑r:Fin k,∑v:Site n,
          ∑mid:Fin (j+1)→Site n,∑i:OldFermionFiber,
          ‖actualOldGroupedDPathStrike (actualOldGroupedCutoff k) U (retreat x ν,ν) b v v
            (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩) i i‖:=by
          simp only [Finset.sum_comm]
        _≤_:=Finset.sum_le_sum fun b _=>(actualOldRootedRotorTraceFiniteTotal432 hk U (retreat x ν,ν) b J)
    _=_:=by simp [C,Finset.sum_const,nsmul_eq_mul]; ring

/-- Exact E2 trace source normalization. Physical h is held;
its single actual output letter weight cancels once and only
once, leaving 1/(β t) times the true rooted trace price. -/
theorem actualOldE2TraceRawWeightedPoint432
    (β h t:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)
    (U:Config n)(x:Site n)(α:Fin 2)(ν:Fin 4)(a:Fin 3)(b:Fin 2)
    (q:Slot n)(d:ActualOldFullGroupedDegreeLabel432 n k)
    (hSpin:‖gammaSpin ν (originalPlusIndex α) (originalMinusIndex b)‖≤1):
    h*‖actualOldEquationPathCoeff β h t U x α
      (.e2Trace ν a b q (actualOldFullGroupedDegreeDecode432 d))‖≤
      (1/(β*t))*‖actualOldTrueGroupedDPathSiteStrike U x ν a q.1 q.1
        (actualOldFullGroupedDegreeDecode432 d) q.2 q.2‖:=by
  simp only [actualOldEquationPathCoeff,norm_mul,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hβ,abs_of_pos (mul_pos hh ht)]
  norm_num
  calc
    _≤h*(1/(h*t)*1*(2/β)*(1/2)*
      ‖actualOldTrueGroupedDPathSiteStrike U x ν a q.1 q.1
        (actualOldFullGroupedDegreeDecode432 d) q.2 q.2‖):=by gcongr
    _=_:=by field_simp [hβ.ne',hh.ne',ht.ne']; ring

end
end XuGap.ActualMicroscopicRowsU01
