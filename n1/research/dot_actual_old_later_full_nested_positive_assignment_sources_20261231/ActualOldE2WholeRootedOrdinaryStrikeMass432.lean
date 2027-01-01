import ActualOldE2OrdinaryRowTriplePhysicalPrice432

/-! Actual forward and three held backward color components,
all true physical source/target sites AND both genuine
fermion fibers, before every signed E2 ordinary row/triple
sum. Rooted derivative already localized at the original
stored strike; the only multiplicity is 12² actual fiber pair.
Source-only. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]{k:ℕ}
local notation "Path" => ActualOldFullGroupedDegreeLabel432 n k

theorem actualOldRootedRotorAllFiberFiniteTotal432
    (hk:0<k)(U:Config n)(e:Link n)(a:Fin 3)(J:ℕ):
    (∑j∈Finset.range (J+1),∑r:Fin k,
      ∑v:Site n,∑mid:Fin (j+1)→Site n,∑w:Site n,
      ∑i:OldFermionFiber,∑i':OldFermionFiber,
      ‖actualOldGroupedDPathStrike (actualOldGroupedCutoff k) U e a v w
        (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩) i i'‖)≤
      144*(k:ℝ)*(∑j∈Finset.range (J+1),actualOldRootedRotorDegreeBudget432 k j):=by
  classical
  calc
    _≤∑j∈Finset.range (J+1),∑r:Fin k,
      ∑v:Site n,∑mid:Fin (j+1)→Site n,∑w:Site n,
      ∑i:OldFermionFiber,∑i':OldFermionFiber,
      actualOldRootedRotorPrice432 U e a v w ⟨(j,r),mid⟩:=
      Finset.sum_le_sum fun j _=>Finset.sum_le_sum fun r _=>
      Finset.sum_le_sum fun v _=>Finset.sum_le_sum fun mid _=>Finset.sum_le_sum fun w _=>
      Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun i' _=>
      actualOldRootedRotorDStrikeBound432 U e a v w i i' ⟨(j,r),mid⟩
    _≤_:=by
      simp_rw [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul]
      simp_rw [show (4*3:ℝ)=12 by norm_num,←mul_assoc,←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (actualOldRootedRotorCompleteFiniteTotal432 hk U e a J) (by norm_num)

theorem actualOldRootedSiteStrikeAllFiberFiniteTotal432
    (hk:0<k)(U:Config n)(x:Site n)(ν:Fin 4)(a:Fin 3)(J:ℕ):
    (∑j∈Finset.range (J+1),∑r:Fin k,
      ∑v:Site n,∑mid:Fin (j+1)→Site n,∑w:Site n,
      ∑i:OldFermionFiber,∑i':OldFermionFiber,
      ‖actualOldTrueGroupedDPathSiteStrike U x ν a v w
        (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩) i i'‖)≤
      4*144*(k:ℝ)*(∑j∈Finset.range (J+1),actualOldRootedRotorDegreeBudget432 k j):=by
  classical
  let C:ℝ:=144*(k:ℝ)*(∑j∈Finset.range (J+1),actualOldRootedRotorDegreeBudget432 k j)
  have hpoint:∀j:ℕ,∀r:Fin k,∀v:Site n,∀mid:Fin (j+1)→Site n,∀w:Site n,
    ∀i i':OldFermionFiber,
    ‖actualOldTrueGroupedDPathSiteStrike U x ν a v w
      (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩) i i'‖≤
      ‖actualOldGroupedDPathStrike (actualOldGroupedCutoff k) U (x,ν) a v w
        (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩) i i'‖+
      ∑b:Fin 3,‖actualOldGroupedDPathStrike (actualOldGroupedCutoff k) U (retreat x ν,ν) b v w
        (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩) i i'‖:=by
    intro j r v mid w i i'
    unfold actualOldTrueGroupedDPathSiteStrike actualOldGroupedDPathSiteStrike
    refine (norm_add_le _ _).trans (add_le_add_left ((norm_sum_le _ _).trans ?_) _)
    apply Finset.sum_le_sum
    intro b _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (actualOldAdjColorEntryBound432 (U (retreat x ν,ν))⁻¹ a b)
  calc
    _≤∑j∈Finset.range (J+1),∑r:Fin k,
      ∑v:Site n,∑mid:Fin (j+1)→Site n,∑w:Site n,
      ∑i:OldFermionFiber,∑i':OldFermionFiber,
      (‖actualOldGroupedDPathStrike (actualOldGroupedCutoff k) U (x,ν) a v w
        (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩) i i'‖+
      ∑b:Fin 3,‖actualOldGroupedDPathStrike (actualOldGroupedCutoff k) U (retreat x ν,ν) b v w
        (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩) i i'‖):=
      Finset.sum_le_sum fun j _=>Finset.sum_le_sum fun r _=>
      Finset.sum_le_sum fun v _=>Finset.sum_le_sum fun mid _=>Finset.sum_le_sum fun w _=>
      Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun i' _=>hpoint j r v mid w i i'
    _≤C+∑b:Fin 3,C:=by
      simp_rw [Finset.sum_add_distrib]
      refine add_le_add (actualOldRootedRotorAllFiberFiniteTotal432 hk U (x,ν) a J) ?_
      calc
        _=∑b:Fin 3,∑j∈Finset.range (J+1),∑r:Fin k,
          ∑v:Site n,∑mid:Fin (j+1)→Site n,∑w:Site n,
          ∑i:OldFermionFiber,∑i':OldFermionFiber,
          ‖actualOldGroupedDPathStrike (actualOldGroupedCutoff k) U (retreat x ν,ν) b v w
            (actualOldFullGroupedDegreeDecode432 ⟨(j,r),mid⟩) i i'‖:=by
          simp only [Finset.sum_comm]
        _≤_:=Finset.sum_le_sum fun b _=>
          actualOldRootedRotorAllFiberFiniteTotal432 hk U (retreat x ν,ν) b J
    _=_:=by simp [C,Finset.sum_const,nsmul_eq_mul]; ring

end
end XuGap.ActualMicroscopicRowsU01
