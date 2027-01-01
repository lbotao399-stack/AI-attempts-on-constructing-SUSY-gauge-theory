import ActualOrdinaryPhysicalGlobalAliasIndex432

/-! True cross-fiber Hermitian orthogonality on every actual
finite fine/coarse mesh. This removes any restriction on the
variation to a prescribed coarse fiber. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}

theorem actualPhysicalDFTRowInner432 (n:ℕ+)(a b:HistAlias n.val):
    (∑x:Paper.Lattice n,actualPhysicalDFTWave432 n a x*
      star (actualPhysicalDFTWave432 n b x))=if a=b then (n.val:ℂ)^4 else 0:=by
  have hconj (x:Paper.Lattice n):
      star (actualPhysicalDFTWave432 n b x)=(actualPhysicalDFTWave432 n b x)⁻¹:=
    actualPhysicalCenteredMeshWaveConj432 n _ _ x
  simp_rw [hconj,actualPhysicalDFTAliasPhase432]
  let E:=actualPhysicalResidueEquiv432 n
  let f:=fun r=>actualAliasPhysicalPhase432 n.val 0 a r*
    (actualAliasPhysicalPhase432 n.val 0 b r)⁻¹
  change (∑x,f (E x))=_
  rw [E.sum_comp]
  exact actualAliasPhysicalOrthogonality432 n.val n.pos 0 a b

def actualA0AllFineWave432 (step:ActualOrdinaryHistoryStep)
    (a:HistAlias M.val)(l:HistAlias step.L)(x:Paper.Lattice N):ℂ:=
  actualPhysicalCenteredMeshWave432 N
    (actualA0FineMeshIndex432 M step (actualPhysicalCenteredMeshIndex432 M a) l)
    (((step.L-1)/2:ℕ):ℤ) x

def actualA0GlobalFinePhase432 (step:ActualOrdinaryHistoryStep)
    (a:HistAlias M.val)(l:HistAlias step.L):ℂ:=
  let c:ℤ:=(((N.val-1)/2:ℕ):ℤ)
  let d:ℤ:=(((step.L-1)/2:ℕ):ℤ)
  Complex.exp (Complex.I*(∑i:Fin 4,(actualPhysicalMeshMomentum432 N
      (actualA0FineMeshIndex432 M step (actualPhysicalCenteredMeshIndex432 M a) l) i:ℂ)*
    ((d-c:ℤ):ℂ)))

theorem actualA0GlobalFineWaveFactor432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(hOdd:step.L%2=1)
    (a:HistAlias M.val)(l:HistAlias step.L)(x:Paper.Lattice N):
    actualPhysicalDFTWave432 N (actualA0FineGlobalIndex432 step hNM a l) x=
      actualA0GlobalFinePhase432 (N:=N) step a l*actualA0AllFineWave432 step a l x:=by
  rw [actualA0FineDFTWaveEq432 step hNM hOdd]
  exact actualPhysicalMeshWaveCenterShift432 N
    (actualA0FineMeshIndex432 M step (actualPhysicalCenteredMeshIndex432 M a) l)
    (((N.val-1)/2:ℕ):ℤ) (((step.L-1)/2:ℕ):ℤ) x

theorem actualA0CrossFiberFineInner432 (step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(hOdd:step.L%2=1)
    (a b:HistAlias M.val)(l k:HistAlias step.L):
    (∑x:Paper.Lattice N,actualA0AllFineWave432 step a l x*
      star (actualA0AllFineWave432 step b k x))=
      if (a,l)=(b,k) then (M.val:ℂ)^4*(step.L:ℂ)^4 else 0:=by
  classical
  by_cases h:(a,l)=(b,k)
  · have ha:a=b:=congrArg Prod.fst h
    have hl:l=k:=congrArg Prod.snd h
    subst b; subst k
    rw [if_pos rfl]
    exact (actualA0FineAliasInnerProduct432 step hNM (actualPhysicalCenteredMeshIndex432 M a) l l).trans
      (by simp)
  · rw [if_neg h]
    let E:=actualA0FineGlobalIndexEquiv432 (N:=N) (M:=M) step hNM
    have hne:E (a,l)≠E (b,k):=fun he=>h (E.injective he)
    have hsum:=actualPhysicalDFTRowInner432 N (E (a,l)) (E (b,k))
    rw [if_neg hne] at hsum
    have hprod:
      actualA0GlobalFinePhase432 (N:=N) step a l*
        star (actualA0GlobalFinePhase432 (N:=N) step b k)*
        (∑x:Paper.Lattice N,actualA0AllFineWave432 step a l x*
          star (actualA0AllFineWave432 step b k x))=0:=by
      change (∑x:Paper.Lattice N,actualPhysicalDFTWave432 N
        (actualA0FineGlobalIndex432 step hNM a l) x*
        star (actualPhysicalDFTWave432 N (actualA0FineGlobalIndex432 step hNM b k) x))=0 at hsum
      simp_rw [actualA0GlobalFineWaveFactor432 step hNM hOdd,map_mul] at hsum
      rw [Finset.mul_sum]
      convert hsum using 1
      apply Finset.sum_congr rfl
      intro x _
      ring
    have h1:actualA0GlobalFinePhase432 (N:=N) step a l≠0:=Complex.exp_ne_zero _
    have h2:star (actualA0GlobalFinePhase432 (N:=N) step b k)≠0:=
      star_ne_zero.mpr (Complex.exp_ne_zero _)
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero h1 h2)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualA0CrossFiberFineInner432
