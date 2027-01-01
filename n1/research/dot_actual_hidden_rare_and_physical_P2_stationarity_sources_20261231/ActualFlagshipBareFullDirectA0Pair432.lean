import ActualOrdinaryA0AllFiberStationarity432
import ActualFlagshipBareDirectFiniteCombination432
import ActualOrdinarySixFaceKPair432

/-! Actual all-mode full direct positive-row pair, for any
physical test V and actual A0 B, using true finite physical DFT
and exact actual signed H Gram. No generic pair read. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
variable {N M:ℕ+}

def actualA0PhysicalDirectFiberPair432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (B:ActualStationaryLink M×Fin 3→ℂ)(V:ActualStationaryLink N×Fin 3→ℂ)
    (a:HistAlias M.val)(c:Fin 3):ℂ:=
  let p:HistMomentum:=fun i=>(actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a) i:ℂ)
  let b:=fun i=>actualA0CoarseFourierAmplitude432 M B a i c
  let v:=fun l i=>actualA0FineFourierAmplitude432 step hNM V a l i c
  ∑l:HistAlias step.L,∑i:Fin 4,
    star (v l i)*((step.L:ℂ)^4*(∑r:Fin 4,
      actualHistCurvatureK432 S (histAliasMomentum step.L p l) i r*
        actualA0AliasVector432 S step p b l r))

/-- The full actual direct pair of arbitrary V against actual A0B,
and the literal physical L⁴ per fine cell; cross-fiber terms vanish
only by the already proved actual physical diagonal pairing. -/
theorem actualFlagshipBareFullDirectA0Pair432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualBareUniformRowChoice432 J κmin row)
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (hL':1<step.L)(hOdd':step.L%2=1)(hJ':0<step.J)(hκ':0<step.κ)
    (B:ActualStationaryLink M×Fin 3→ℂ)(V:ActualStationaryLink N×Fin 3→ℂ):
    actualFlagshipBareDirectPhysicalPair432 steps row (fun _=>(((step.L-1)/2:ℕ):ZMod N.val))
      V (actualFlagshipBareComplexA0432 steps step B)=
    (M.val:ℂ)^4*(∑a:HistAlias M.val,∑c:Fin 3,
      actualA0PhysicalDirectFiberPair432 (actualOrdinaryBareDiagonalHistory432 steps) step hNM B V a c):=by
  classical
  let S:=actualOrdinaryBareDiagonalHistory432 steps
  let T:=HistAlias M.val×HistAlias step.L
  let U:=fun t:T=>fun i:Fin 4×Fin 3=>
    actualA0FineFourierAmplitude432 step hNM V t.1 t.2 i.1 i.2
  let W:=fun t:T=>fun i:Fin 4×Fin 3=>
    actualA0FineAliasAmplitude432 S step
      (actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M t.1))
      (fun j=>actualA0CoarseFourierAmplitude432 M B t.1 j.1 j.2) t.2 i.1 i.2
  let v:=fun t:T=>actualPhysicalFinePotentialWave432 (N:=N) step t.1 t.2 (U t)
  let w:=fun t:T=>actualPhysicalFinePotentialWave432 (N:=N) step t.1 t.2 (W t)
  have hL:∀s∈steps,1<s.L:=fun s hs=>by have hh:=(actualHistAdmissionWidths432 J steps hA s hs).2.1; omega
  have hOdd:∀s∈steps,s.L%2=1:=fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1
  have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  have hV:V=(fun e=>∑t:T,(1:ℂ)*v t e):=by
    funext e
    rw [Fintype.sum_prod_type]
    simpa [v,U,actualPhysicalFinePotentialWave432,actualA0AllFineWave432] using
      actualA0FullFineTestDecomposition432 step hNM hOdd' V e
  have hW:actualFlagshipBareComplexA0432 steps step B=(fun e=>∑t:T,(1:ℂ)*w t e):=by
    funext e
    rw [Fintype.sum_prod_type]
    simpa [w,W,S,actualPhysicalFinePotentialWave432,actualA0AllFineWave432] using
      actualFlagshipBareA0FullFineDecomposition432 steps step hNM hL hOdd hκ0 hL' hOdd' hJ' hκ' B e
  have hAbs:=actualFlagshipBareEllCoverAbsFromHistory432 J steps hA hJ κmin hmin hκ row hRow
  conv_lhs => rw [hV,hW,actualFlagshipBareDirectPhysicalPairFiniteCombination432 steps row hAbs]
  simp only [map_one,one_mul]
  have hPair (t t':T):
    actualFlagshipBareDirectPhysicalPair432 steps row (fun _=>(((step.L-1)/2:ℕ):ZMod N.val))
      (v t) (w t')=
      if t=t' then (M.val:ℂ)^4*(step.L:ℂ)^4*
        ∑c:Fin 3,actualHistorySixFaceGram432 S
          (fun i=>(actualPhysicalMeshMomentum432 N (actualA0FineMeshIndex432 M step
            (actualPhysicalCenteredMeshIndex432 M t.1) t.2) i:ℂ))
          (fun i=>U t (i,c)) (fun i=>W t' (i,c)) else 0:=by
    exact actualFlagshipBareDirectPairOnFineModes432 J steps hA hJ κmin hmin hκ row hRow
      step hNM hOdd' t.1 t'.1 t.2 t'.2 (U t) (W t')
  simp_rw [hPair]
  have hdiag (t:T):
      (∑t':T,if t=t' then (M.val:ℂ)^4*(step.L:ℂ)^4*
        ∑c:Fin 3,actualHistorySixFaceGram432 S
          (fun i=>(actualPhysicalMeshMomentum432 N (actualA0FineMeshIndex432 M step
            (actualPhysicalCenteredMeshIndex432 M t.1) t.2) i:ℂ))
          (fun i=>U t (i,c)) (fun i=>W t' (i,c)) else 0)=
      (M.val:ℂ)^4*(step.L:ℂ)^4*
        ∑c:Fin 3,actualHistorySixFaceGram432 S
          (fun i=>(actualPhysicalMeshMomentum432 N (actualA0FineMeshIndex432 M step
            (actualPhysicalCenteredMeshIndex432 M t.1) t.2) i:ℂ))
          (fun i=>U t (i,c)) (fun i=>W t (i,c)):=by
    rw [Finset.sum_eq_single t]
    · simp
    · intro t' _ ht'; simp [Ne.symm ht']
    · simp
  simp_rw [hdiag,actualA0FineMeshMomentumAlias432 step hNM]
  rw [Fintype.sum_prod_type]
  simp_rw [←mul_assoc,←Finset.mul_sum]
  -- The remaining finite color/alias order is merely a sum interchange.
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  unfold actualA0PhysicalDirectFiberPair432
  simp_rw [actualHistorySixFaceKPair432 S _ (fun i=>by simp)]
  -- Replace the real physical alias embedding by the identical native
  -- HistMomentum alias and actual amplitude vector.
  have hk (l:HistAlias step.L):
      (fun i=>(physicalAliasMomentum step.L (actualPhysicalMeshMomentum432 M
        (actualPhysicalCenteredMeshIndex432 M a)) l i:ℂ))=
      histAliasMomentum step.L (fun i=>(actualPhysicalMeshMomentum432 M
        (actualPhysicalCenteredMeshIndex432 M a) i:ℂ)) l:=by
    funext i
    simp [physicalAliasMomentum,histAliasMomentum,Int.cast_sub]
  simp_rw [hk]
  unfold U W actualA0FineAliasAmplitude432 actualA0AliasVector432
  simp_rw [Finset.mul_sum]
  ring_nf

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFlagshipBareFullDirectA0Pair432
