import Step05ActualNativeA0AdmittedModeRead432

/-! Exact finite physical coarse Fourier expansion through the actual
native A0 kernel. Every infinite lift uses the literal summable
old A0 coefficient; no modewise replacement of the stationary field. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators Matrix
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

def rawTopNativeCoarseFieldAmp432(B:Link M.val→Fin 3→ℂ)(a:HistAlias M.val)(j:Fin 4)(c:Fin 3):ℂ:=
  (1/(M.val:ℂ)^4)*∑x:Site M.val,(actualOldNativeDFT432 M a x)⁻¹*B (x,j) c

theorem rawTopNativeCoarseFieldExpansion432(B:Link M.val→Fin 3→ℂ)(e:Link M.val)(c:Fin 3):
    B e c=∑a:HistAlias M.val,actualOldNativeDFT432 M a e.1*rawTopNativeCoarseFieldAmp432 B a e.2 c:=by
  unfold rawTopNativeCoarseFieldAmp432
  simp_rw [←mul_assoc,mul_comm _ (1/(M.val:ℂ)^4),mul_assoc,←Finset.mul_sum]
  exact (actualOldNativeDFTExactInversion432 M (fun x=>B (x,e.2) c) e.1).symm

theorem rawTopNativeComplexA0AdmittedSummable432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd':step.L%2=1)(hL':3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκ':κmin≤step.κ)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)
    (B:Link M.val→Fin 3→ℂ)(e:Link N.val)(c:Fin 3):
    Summable (fun z:LiftVector=>∑j:Fin 4,
      (actualA0LiteralCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step
        (actualA0OriginalNativeRegisteredResidue432 step e.1) e.2 j z:ℂ)*
      B (actualA0OriginalNativeSiteOfCoord432
        (fun k=>actualA0OriginalNativeRegisteredParent432 (M:=M) step e.1 k+(z k:ZMod M.val)),j) c):=by
  let r:=actualA0OriginalNativeRegisteredResidue432 step e.1
  let C:=fun z j=>actualA0LiteralCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step r e.2 j z
  let K:=∑x:Site M.val,∑j:Fin 4,‖B (x,j) c‖
  have hs(j:Fin 4):Summable (fun z:LiftVector=>(C z j:ℂ)*B
      (actualA0OriginalNativeSiteOfCoord432
        (fun k=>actualA0OriginalNativeRegisteredParent432 (M:=M) step e.1 k+(z k:ZMod M.val)),j) c):=by
    have hc:Summable (fun z:LiftVector=>|C z j|):=
      rawTopNativeA0AdmittedCoeffAbs432 J steps step hA hJ hOdd' hL' hK hJK hKJ κmin hmin hκ hκ'
        (actualA0CenteredResidueLift432 step r) (rawTopNativeA0CenteredResidueBound432 step r) e.2 j
    apply Summable.of_norm_bounded (hc.mul_right K)
    intro z
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    let x:=actualA0OriginalNativeSiteOfCoord432 (fun k=>
      actualA0OriginalNativeRegisteredParent432 (M:=M) step e.1 k+(z k:ZMod M.val))
    change ‖B (x,j) c‖≤K
    have h1:‖B (x,j) c‖≤∑j:Fin 4,‖B (x,j) c‖:=
      Finset.single_le_sum (f:=fun i:Fin 4=>‖B (x,i) c‖) (fun i _=>norm_nonneg _) (Finset.mem_univ j)
    exact h1.trans (Finset.single_le_sum (f:=fun y:Site M.val=>∑j:Fin 4,‖B (y,j) c‖) (fun y _=>Finset.sum_nonneg (fun j _=>norm_nonneg _)) (Finset.mem_univ x))
  exact (hasSum_sum (s:=Finset.univ) (fun j _=>(hs j).hasSum)).summable

theorem rawTopNativeComplexA0AdmittedFiniteSum432
    {I:Type}[Fintype I]
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd':step.L%2=1)(hL':3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκ':κmin≤step.κ)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)
    (B:I→Link M.val→Fin 3→ℂ)(e:Link N.val)(c:Fin 3):
    rawTopNativeComplexStationaryA0432 (N:=N) (M:=M) steps step (fun e c=>∑i:I,B i e c) e c=
      ∑i:I,rawTopNativeComplexStationaryA0432 (N:=N) (M:=M) steps step (B i) e c:=by
  let C:=fun i z=>∑j:Fin 4,
      (actualA0LiteralCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step
        (actualA0OriginalNativeRegisteredResidue432 step e.1) e.2 j z:ℂ)*
      B i (actualA0OriginalNativeSiteOfCoord432
        (fun k=>actualA0OriginalNativeRegisteredParent432 (M:=M) step e.1 k+(z k:ZMod M.val)),j) c
  have hs(i:I):HasSum (C i) (∑'z,C i z):=
    (rawTopNativeComplexA0AdmittedSummable432 J steps step hA hJ hOdd' hL' hK hJK hKJ κmin hmin hκ hκ' hL hOdd (B i) e c).hasSum
  have h:=hasSum_sum (s:=Finset.univ) (fun i _=>hs i)
  unfold rawTopNativeComplexStationaryA0432
  simp_rw [Finset.mul_sum]
  have he(z:LiftVector):
      (∑j:Fin 4,∑i:I,(actualA0LiteralCenteredPhysicalCoeff432 (actualOldDiagonalHistory432 steps) step
        (actualA0OriginalNativeRegisteredResidue432 step e.1) e.2 j z:ℂ)*
      B i (actualA0OriginalNativeSiteOfCoord432
        (fun k=>actualA0OriginalNativeRegisteredParent432 (M:=M) step e.1 k+(z k:ZMod M.val)),j) c)=
      ∑i:I,C i z:=Finset.sum_comm
  simp_rw [he]
  exact h.tsum_eq

theorem rawTopNativeComplexA0AdmittedFullModeRead432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd':step.L%2=1)(hL':3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκ':κmin≤step.κ)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)
    (hNM:N.val=step.L*M.val)(B:Link M.val→Fin 3→ℂ)(e:Link N.val)(c:Fin 3):
    rawTopNativeComplexStationaryA0432 (N:=N) (M:=M) steps step B e c=
    ∑a:HistAlias M.val,∑l:HistAlias step.L,
      actualOldNativePeriodicWave432 (actualOldFineAliasIndex432 (M:=M) step.L (actualPhysicalCenteredMeshIndex432 M a) l) e.1*
      ∑j:Fin 4,actualRegularA0Alias (actualOrdinaryBareDiagonalHistory432 steps) step
        (fun k=>(actualPhysicalMeshMomentum432 M (actualPhysicalCenteredMeshIndex432 M a) k:ℂ)) l e.2 j*
        rawTopNativeCoarseFieldAmp432 B a j c:=by
  let W:=fun (a:HistAlias M.val)(e:Link M.val)(c:Fin 3)=>
    actualOldNativeDFT432 M a e.1*rawTopNativeCoarseFieldAmp432 B a e.2 c
  have he:B=(fun e c=>∑a:HistAlias M.val,W a e c):=by
    funext e c
    exact rawTopNativeCoarseFieldExpansion432 B e c
  nth_rw 1 [he]
  rw [rawTopNativeComplexA0AdmittedFiniteSum432 J steps step hA hJ hOdd' hL' hK hJK hKJ κmin hmin hκ hκ' hL hOdd]
  apply Finset.sum_congr rfl
  intro a _
  exact rawTopNativeComplexA0AdmittedWaveRead432 J steps step hA hJ hOdd' hL' hK hJK hKJ κmin hmin hκ hκ' hL hOdd hNM a
    (rawTopNativeCoarseFieldAmp432 B a) e c

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeComplexA0AdmittedFullModeRead432
