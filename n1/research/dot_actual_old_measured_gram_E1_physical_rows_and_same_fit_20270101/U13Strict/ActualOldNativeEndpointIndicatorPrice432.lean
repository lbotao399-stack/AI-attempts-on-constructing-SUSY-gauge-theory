import ActualOldScalarCoverRebind432

/-! Positive incidence before signed cancellation: one complete
coordinate lift, finite endpoint roster, and absolutely summable
coefficient price. Supports row/column and stored-hit counting. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators

theorem actualOldNativeFiniteEndpointTsumPrice432 {J:Type}[Fintype J]
    (f:J→LiftVector→ℝ)(g:LiftVector→ℝ)
    (hf:∀j,Summable (f j))(hg:Summable g)
    (hPrice:∀z,∑j:J,f j z≤g z):
    (∑j:J,∑'z:LiftVector,f j z)≤∑'z:LiftVector,g z:=by
  rw [←Summable.tsum_finsetSum (fun j _=>hf j)]
  exact (summable_sum (s:=Finset.univ) (fun j _=>hf j)).tsum_le_tsum hPrice hg

theorem actualOldNativeEndpointIndicatorPrice432 {J:Type}[Fintype J]
    (h:LiftVector→ℝ)(hh:Summable h)(h0:∀z,0≤h z)(P:J→LiftVector→Prop)
    [∀j z,Decidable (P j z)](k:ℕ)
    (hCount:∀z,((Finset.univ.filter fun j=>P j z):Finset J).card≤k):
    (∑j:J,∑'z:LiftVector,if P j z then h z else 0)≤(k:ℝ)*∑'z:LiftVector,h z:=by
  have hf:∀j:J,Summable (fun z=>if P j z then h z else 0):=fun j=>
    Summable.of_nonneg_of_le (fun z=>by split <;> simp_all) (fun z=>by split <;> simp_all) hh
  rw [←tsum_mul_left]
  apply actualOldNativeFiniteEndpointTsumPrice432 _ _ hf (hh.mul_left _)
  intro z
  rw [←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCount z) (h0 z)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeEndpointIndicatorPrice432
