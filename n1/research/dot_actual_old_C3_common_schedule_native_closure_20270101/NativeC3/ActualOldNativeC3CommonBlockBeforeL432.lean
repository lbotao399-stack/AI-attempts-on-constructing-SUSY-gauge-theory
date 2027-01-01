import ActualOldNativeC3ScheduledAdjacentRows432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
/-- One actual ordinary block width shared across all current filter
orders in a fixed admitted roster. No number of history steps occurs. -/
def actualOldNativeC3CommonBlockSquareThreshold432 (Jmax:ℕ)(κmin D:ℝ):ℝ:=
  ∑J ∈ Finset.range (Jmax+1),actualOldNativeC3BlockSquareThreshold432 J κmin D

theorem actualOldNativeC3CommonBlockSquareThresholdDominates432 (J Jmax:ℕ)
    (hJ:J≤Jmax)(κmin D:ℝ):
    actualOldNativeC3BlockSquareThreshold432 J κmin D≤
      actualOldNativeC3CommonBlockSquareThreshold432 Jmax κmin D:=by
  unfold actualOldNativeC3CommonBlockSquareThreshold432
  exact Finset.single_le_sum
    (f:=fun J=>actualOldNativeC3BlockSquareThreshold432 J κmin D)
    (fun _ _=>actualOldNativeC3BlockSquareThresholdNonneg432 _ _ _)
    (Finset.mem_range.mpr (by omega))

theorem actualOldNativeC3CommonBlockOddExists432 (Jmax:ℕ)(κmin D:ℝ)(L0:ℕ):
    ∃L:ℕ,L%2=1∧3≤L∧L0≤L∧
      ∀J≤Jmax,actualOldNativeC3BlockSquareThreshold432 J κmin D≤(L:ℝ)^2:=by
  let B:=actualOldNativeC3CommonBlockSquareThreshold432 Jmax κmin D
  have hB:0≤B:=Finset.sum_nonneg
    (fun j _=>actualOldNativeC3BlockSquareThresholdNonneg432 j κmin D)
  obtain ⟨n,hn⟩:=exists_nat_ge (Real.sqrt B)
  refine ⟨2*(n+L0+1)+1,by omega,by omega,by omega,?_⟩
  intro J hJ
  have hN:(n:ℝ)≤((2*(n+L0+1)+1:ℕ):ℝ):=by exact_mod_cast (show n≤2*(n+L0+1)+1 by omega)
  have hh:=pow_le_pow_left₀ (Real.sqrt_nonneg _) (hn.trans hN) 2
  rw [Real.sq_sqrt hB] at hh
  exact (actualOldNativeC3CommonBlockSquareThresholdDominates432 J Jmax hJ κmin D).trans hh
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeC3CommonBlockOddExists432
