import ActualOldNativeSignedInputInsertionCore432
import ActualOldNativeSignedAffineCoordinateInverse432
/-! Exact finite transpose between the same physical signed input
map and the original signed physical affine column. No lost negative
predecessor, no independent rotated derivative, no new kernel. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldNativeSignedDirectionalColumnSum432
    (U:Config n)(h:ActualOldNativeAffineChannel432)
    (a:ActualFrameInput n)(D:(Link n×Fin 3)→ℝ):
    (∑p:Link n×Fin 3,actualOldNativeSignedFrameInput432 U h a p*D p)=
      ∑q:Link n×Fin 3,a q*actualOldNativeAffinePhysicalColumn432 U h D q:=by
  classical
  let e:=actualOldNativeAffineSignedStoredEquiv432 (n:=n) h
  rw [Fintype.sum_prod_type]
  have hr:(∑x:Link n,∑c:Fin 3,actualOldNativeSignedFrameInput432 U h a (x,c)*D (x,c))=
      ∑x:Link n,∑c:Fin 3,actualOldNativeSignedFrameInput432 U h a (e.symm x,c)*D (e.symm x,c):=by
    exact Fintype.sum_equiv e _ _ (fun x=>by simp only [Equiv.symm_apply_apply])
  rw [hr]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  let y:=actualOldNativeAffineSignedStoredInv432 h x
  have hy:e.symm x=y:=rfl
  have hxy:actualOldNativeAffineSignedStored432 h y=x:=actualOldNativeAffineSignedStoredInvRight432 h x
  simp only [hy,actualOldNativeAffinePhysicalColumn432,show actualOldNativeAffineSignedStoredInv432 h x=y from rfl]
  by_cases hp:h.2 y.2=true
  · simp only [actualOldNativeSignedFrameInput432,hxy,hp,if_true]
    apply Finset.sum_congr rfl
    intro c _
    simp [Finset.sum_ite_eq']
  · have hn:h.2 y.2=false:=Bool.eq_false_of_not_eq_true hp
    simp only [actualOldNativeSignedFrameInput432,hxy,hn,Bool.false_eq_true,if_false,actualOldRootColorRotate432]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedDirectionalColumnSum432
