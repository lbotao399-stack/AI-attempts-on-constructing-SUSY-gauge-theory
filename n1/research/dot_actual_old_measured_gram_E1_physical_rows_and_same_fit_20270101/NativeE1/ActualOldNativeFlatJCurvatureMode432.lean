import ActualOldNativePhysicalCurlMode432
import ActualOldUncutPhysicalMNWaveActionCoreUnified432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
variable {P:ℕ+}
local instance : NeZero P.val:=⟨P.ne_zero⟩
def actualOldNativeFlatJCurvature432 (S:ActualDiagonalPoleSplit)(σ cd:ℝ)(B:ActualRootBounds)
    (F:RegisteredFace P.val×Fin 3→ℂ)(f:FC (RegisteredFace P.val)):ℂ:=
  if f.2.1=0 then (Real.sqrt cd:ℂ)*F (f.1,f.2.2)
  else ∑q:RegisteredFace P.val×Fin 3,
    (actualOldUncutFlatCanonical432 (restrictActualRealMomentum (actualEllSymbol S σ cd B))
      f.1.1 q.1.1 f.1.2 q.1.2 f.2.2 q.2:ℂ)*F q
theorem actualOldNativeFlatJCurvatureFiniteSum432{I:Type}[Fintype I]
    (S:ActualDiagonalPoleSplit)(σ cd:ℝ)(B:ActualRootBounds)
    (F:I→RegisteredFace P.val×Fin 3→ℂ)(f:FC (RegisteredFace P.val)):
    actualOldNativeFlatJCurvature432 S σ cd B (fun q=>∑i:I,F i q) f=
      ∑i:I,actualOldNativeFlatJCurvature432 S σ cd B (F i) f:=by
  unfold actualOldNativeFlatJCurvature432
  by_cases h:f.2.1=0
  · simp [h,Finset.mul_sum]
  · simp only [h,if_false,Finset.mul_sum]
    exact Finset.sum_comm
theorem actualOldNativeFlatJCurvatureOneWave432
    (S:ActualDiagonalPoleSplit)(σ cd:ℝ)(B:ActualRootBounds)
    (hell:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualEllSymbol S σ cd B)))
    (m:LiftVector)(hm:actualPhysicalMeshMomentum432 P m∈physicalMomentumBox)
    (v:HistTwo×Fin 3→ℂ)(f:FC (RegisteredFace P.val)):
    actualOldNativeFlatJCurvature432 S σ cd B
      (fun q=>actualOldNativePeriodicWave432 m q.1.1*v (q.1.2,q.2)) f=
      actualOldNativePeriodicWave432 m f.1.1*
        ∑I:HistTwo,actualJSymbol S σ cd B (fun i=>(actualPhysicalMeshMomentum432 P m i:ℂ))
          (registeredDoubledFace f.1.2 f.2.1) I*v (I,f.2.2):=by
  unfold actualOldNativeFlatJCurvature432
  by_cases h:f.2.1=0
  · simp [h,registeredDoubledFace,actualJSymbol]
    ring
  · simp only [h,if_false,registeredDoubledFace,actualJSymbol]
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
    rw [Finset.sum_comm (s:=(Finset.univ:Finset (Site P.val))) (t:=(Finset.univ:Finset HistTwo))]
    simp_rw [Finset.sum_comm (s:=(Finset.univ:Finset (Site P.val))) (t:=(Finset.univ:Finset (Fin 3)))]
    -- normalize physical site, plane and color in this order
    simp_rw [←mul_assoc,←Finset.sum_mul]
    have hread (I:HistTwo)(d:Fin 3):
        (∑x:Site P.val,(actualOldUncutFlatCanonical432
          (restrictActualRealMomentum (actualEllSymbol S σ cd B)) f.1.1 x f.1.2 I f.2.2 d:ℂ)*
          actualOldNativePeriodicWave432 m x)=
          actualOldNativePeriodicWave432 m f.1.1*
            actualEllSymbol S σ cd B (fun i=>(actualPhysicalMeshMomentum432 P m i:ℂ)) f.1.2 I*
            (if f.2.2=d then 1 else 0):=
      actualOldUncutCanonicalOneWave432 _ m hm f.1.2 I f.2.2 d f.1.1
        (hell.continuous _ _) (hell.seam _ _) (hell.reality _ _) (hell.absolute _ _)
    simp_rw [hread]
    simp
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _;ring
end Step17Source.Occupied.Marked
