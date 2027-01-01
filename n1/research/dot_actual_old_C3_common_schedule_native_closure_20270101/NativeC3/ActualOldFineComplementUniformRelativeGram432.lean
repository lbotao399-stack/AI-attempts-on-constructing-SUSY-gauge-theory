import ActualOldFineComplementUniformRelativeAliases432
import ActualOldFineComplementGramPSD432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators ComplexOrder MatrixOrder
def actualOldFineComplementRelativeGramConst432 (J K:ℕ)(κmin w:ℝ):ℝ:=
  actualOldFineComplementRelativeConst432 J K κmin w*(∑'z:ℤ,actualHistIntegerWeight432 z)^4
theorem actualOldFineComplementUniformRelativeGram432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (w:ℝ)(hw:0<w)(hwU:w≤actualOldNativeTUniformWidth432 J step.J κmin)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p)(hbox:∀i,|(p i).re|≤Real.pi):
    let S:=actualOldDiagonalHistory432 steps
    (((actualOldFineComplementRelativeGramConst432 J step.J κmin w/(step.L:ℝ)^2:ℝ):ℂ) •
      actualOrdinaryCoarseComplementGram432 S step p-actualOrdinaryFineComplementGram432 S step p).PosSemidef:=by
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let K:=step.J
  let F:=actualOrdinaryFineComplement432 S step p
  let C:=actualOrdinaryCoarseComplement432 S step p
  let B:=actualOldFineComplementRelativeConst432 J K κmin w
  let W:ℝ:=(∑'z:ℤ,actualHistIntegerWeight432 z)^4
  let L:ℝ:=step.L
  have hLp:0<L:=by dsimp [L];exact_mod_cast step.hL
  have hB:0≤B:=by unfold B actualOldFineComplementRelativeConst432;positivity
  have hAO:ActualHistUniformAdmission432 K (steps++[step]):=
    actualHistUniformAdmissionSnoc432 J steps step hA hOdd hL hK hJK hKJ
  have hκO:∀s∈steps++[step],κmin≤s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hκ s hs
    · have he:s=step:=by simpa using hs
      subst s;exact hκs
  have hLs:∀s∈steps,1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 J steps hA s hs).2.1;omega
  have hLo:∀s∈steps++[step],1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 K (steps++[step]) hAO s hs).2.1;omega
  have hκ0:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  have hκo:∀s∈steps++[step],0<s.κ:=fun s hs=>hmin.trans_le (hκO s hs)
  have hHi:∀l:HistAlias step.L,((actualRegularHsymbol S (histAliasMomentum step.L p l))⁻¹).IsHermitian:=
    fun l=>(actualOldDiagonalHistoryHPosDefReal432 steps hLs hκ0 _
      (actualHistoryAliasRealCube432 step.L step.hL p hp l)).inv.1
  have hO:((actualRegularHsymbol O p)⁻¹).IsHermitian:=by
    dsimp [O,S];rw [←actualOldNativeHistorySnoc432]
    exact (actualOldDiagonalHistoryHPosDefReal432 (steps++[step]) hLo hκo p hp).inv.1
  have hn:ActualHistoryNumericalCube432 p:=fun i=>⟨(hbox i).trans (by linarith),by simp [(hp i).1]⟩
  have hR:∀l:HistAlias step.L,∀i,(histAliasMomentum step.L p l i).im=0:=
    fun l i=>(actualHistoryAliasRealCube432 step.L step.hL p hp l i).1
  have hT:∀l:HistAlias step.L,actualRegularTAliasDual S step p l=(actualRegularTAlias S step p l)ᴴ:=
    fun l=>actualOldUniformTAliasReality432 J steps step hA hOdd hL κmin hmin hκ hκs p hn (fun i=>(hp i).1) l
  have hG:=actualOldFineComplementGram432 S step p hR hHi hT
  have hC:=actualOrdinaryCoarseGramHermitian432 S step p (fun i=>(hp i).1) hO
  have hsum (u:HistTwo→ℂ):L^4*∑l:HistAlias step.L,actualHistVecNormSq432 (F l*ᵥu)≤
      (B*W/L^2)*actualHistVecNormSq432 (C*ᵥu):=by
    have hh (l:HistAlias step.L):actualHistVecNormSq432 (F l*ᵥu)≤
        B/L^6*actualHistAliasWeight432 step.L (K-1) l^2*actualHistVecNormSq432 (C*ᵥu):=
      actualOldFineComplementUniformRelativeAliases432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs w hw hwU p hp hbox l u
    have hMass:=actualHistAliasWeightMass432 step.L (K-1) (by dsimp [K];omega)
    have hPos:=actualHistVecNormSqNonneg432 (C*ᵥu)
    calc
      _≤L^4*∑l:HistAlias step.L,B/L^6*actualHistAliasWeight432 step.L (K-1) l^2*
          actualHistVecNormSq432 (C*ᵥu):=mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun l _=>hh l)) (by positivity)
      _=(L^4*(B/L^6)*actualHistVecNormSq432 (C*ᵥu))*
          (∑l:HistAlias step.L,actualHistAliasWeight432 step.L (K-1) l^2):=by
        simp only [←Finset.sum_mul,←Finset.mul_sum];ring
      _≤(L^4*(B/L^6)*actualHistVecNormSq432 (C*ᵥu))*W:=
        mul_le_mul_of_nonneg_left hMass (by positivity)
      _=_:=by field_simp [hLp.ne'] <;> ring
  change (((B*W/L^2:ℝ):ℂ) • actualOrdinaryCoarseComplementGram432 S step p-
    actualOrdinaryFineComplementGram432 S step p).PosSemidef
  rw [hG,hC]
  have h:=actualOldFineComplementGramPSD432 F C (L^4) (B*W/L^2) hsum
  simpa [L,F,C] using h
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFineComplementUniformRelativeGram432
