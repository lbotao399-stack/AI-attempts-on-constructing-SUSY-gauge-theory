import ActualOldOrdinaryRootedCenteredCurl432
import ActualOrdinaryA0FullPhysicalDecomposition432
import ActualOrdinaryPhysicalCoarseNoiseMesh432

/-! Original old uncut physical J rows on the true centered
stationary potential. Native physical read at x+c_L and y, respectively,
is exact; each Fourier row is J(k)d1(k). The actual ell root is
the old Wilson-start history, no hard-two prefix. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualSixPhysicalRows851
noncomputable section
open scoped BigOperators Matrix
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "F" => RegisteredFace N.val

def actualOldPhysicalJCurvature432(S:ActualDiagonalPoleSplit)(σ cd:ℝ)(root:ActualRootBounds)
    (C:RegisteredFace N.val×Fin 3→ℂ)(q:FC F):ℂ:=
  if q.2.1=0 then (Real.sqrt cd:ℂ)*C(q.1,q.2.2) else
    ∑r:RegisteredFace N.val×Fin 3,
      (actualOldUncutFlatCanonical432 (restrictActualRealMomentum (actualEllSymbol S σ cd root))
        q.1.1 r.1.1 q.1.2 r.1.2 q.2.2 r.2:ℂ)*C r

theorem actualOldPhysicalJCurvatureMode432(S:ActualDiagonalPoleSplit)(σ cd:ℝ)(root:ActualRootBounds)
    (h:ActualOldFourierSymbolReceipt432 (restrictActualRealMomentum (actualEllSymbol S σ cd root)))
    (cut:Paper.Lattice N)(m:LiftVector)(hm:actualPhysicalMeshMomentum432 N m∈physicalMomentumBox)
    (v:HistTwo×Fin 3→ℂ)(q:FC F):
    actualOldPhysicalJCurvature432 S σ cd root
      (fun f=>actualOldNativePeriodicWave432 m f.1.1*v(f.1.2,f.2)) q=
      actualOldNativePeriodicWave432 m q.1.1*
        ∑b:HistTwo,actualJSymbol S σ cd root (fun i=>(actualPhysicalMeshMomentum432 N m i:ℂ))
          (registeredDoubledFace q.1.2 q.2.1) b*v(b,q.2.2):=by
  unfold actualOldPhysicalJCurvature432
  by_cases hj:q.2.1=0
  · rw [if_pos hj]
    simp [registeredDoubledFace,hj,actualJSymbol]
    ring
  · rw [if_neg hj]
    let sym:=restrictActualRealMomentum (actualEllSymbol S σ cd root)
    have hsum:(∑r:RegisteredFace N.val×Fin 3,
      (actualOldUncutFlatCanonical432 sym q.1.1 r.1.1 q.1.2 r.1.2 q.2.2 r.2:ℂ)*
      (actualOldNativePeriodicWave432 m r.1.1*v (r.1.2,r.2)))=
      ∑b:HistTwo,∑c:Fin 3,v(b,c)*
      (∑y:Site N.val,(actualOldUncutFlatCanonical432 sym q.1.1 y q.1.2 b q.2.2 c:ℂ)*
        actualOldNativePeriodicWave432 m y):=by
      simp only [Fintype.sum_prod_type,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      apply Finset.sum_congr rfl
      intro y _
      ring
    rw [hsum]
    simp_rw [actualOldUncutCanonicalOneWave432 sym cut m hm _ _
      _ _ _ (h.continuous _ _) (h.seam _ _) (h.reality _ _) (h.absolute _ _)]
    simp [registeredDoubledFace,hj,actualJSymbol,sym,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm]

theorem actualOldPhysicalJCurvatureFiniteSum432{K:Type}[Fintype K]
    (S:ActualDiagonalPoleSplit)(σ cd:ℝ)(root:ActualRootBounds)
    (C:K→RegisteredFace N.val×Fin 3→ℂ)(q:FC F):
    actualOldPhysicalJCurvature432 S σ cd root (fun e=>∑i:K,C i e) q=
      ∑i:K,actualOldPhysicalJCurvature432 S σ cd root (C i) q:=by
  unfold actualOldPhysicalJCurvature432
  split_ifs with h
  · rw [Finset.mul_sum]
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]

theorem actualOldCenteredFineCurlWaveRead432(L:ℕ)(cut:Paper.Lattice N)
    (m:LiftVector)(u:Fin 4×Fin 3→ℂ)(f:F×Fin 3):
    actualOrdinaryComplexF1432 (fun e=>actualPhysicalCenteredMeshWave432 N m
      (((L-1)/2:ℕ):ℤ) e.1.1*u(e.1.2,e.2))
      (actualCenteredFineCoord N L cut (siteEquiv N cut f.1.1),f.1.2,f.2)=
      actualOldNativePeriodicWave432 m f.1.1*
        ∑i:Fin 4,histD1 (fun j=>(actualPhysicalMeshMomentum432 N m j:ℂ)) f.1.2 i*u(i,f.2):=by
  rw [actualOrdinaryComplexF1MeshHistD1432,actualOldCenteredFineWaveRead432]

theorem actualOldCenteredCoarseCurlWaveRead432(cut:Paper.Lattice N)
    (m:LiftVector)(u:Fin 4×Fin 3→ℂ)(f:F×Fin 3):
    actualOrdinaryComplexF1432 (fun e=>actualPhysicalCenteredMeshWave432 N m 0 e.1.1*u(e.1.2,e.2))
      (actualCenteredCoarseCoord N cut (siteEquiv N cut f.1.1),f.1.2,f.2)=
      actualOldNativePeriodicWave432 m f.1.1*
        ∑i:Fin 4,histD1 (fun j=>(actualPhysicalMeshMomentum432 N m j:ℂ)) f.1.2 i*u(i,f.2):=by
  rw [actualOrdinaryComplexF1MeshHistD1432,actualOldCenteredCoarseWaveRead432]

end
end Step17Source.Occupied.Marked
