import ActualHistoryC3EntryLower432
import ActualOrdinaryResponseUniform432
import ActualHistoryC3UniformPositive432
import ActualOldNativeZeroSigmaCpreUniformCap432
import ActualOldNativeC3UniformLiteralFactor432
import ActualOldFineComplementUniformRelativeGram432
import ActualOldNativeCpreScheduleCore432

/-! Actual admitted old-history C3 range lower. Both literal Z0 and
Fine Gram relative budgets are computed from the same original
corrected T. Sigma schedule is chosen before L: sigma_out covers
the zero-sigma Bianchi entry bound plus two; actual L suppresses
sigma_fine times the actual relative fine complement cost. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Set MeasureTheory
open scoped Matrix BigOperators ComplexOrder Matrix.Norms.Elementwise

theorem actualOldNativeC3RangeFromOriginalBudgets432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ':ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ:0≤σ)(hσ':0≤σ')(C:ActualRootBounds)(D:ℝ)(hD:0≤D)
    (hDen:∀ε:ℤ,ε=1 ∨ ε= -1→∀a:Fin 4,∀p:HistMomentum,‖p‖≤6→
      ‖(((ε:ℂ)*Complex.I*(∫t in (0:ℝ)..1,Complex.exp ((ε:ℂ)*Complex.I*(t:ℂ)*p a))))⁻¹‖≤D)
    (wcf:ℝ)(hwcf:0<wcf)(hwU:wcf≤actualOldNativeTUniformWidth432 J step.J κmin)
    (hSigma:actualOldNativeC3Z0Cost432 J step.J κmin D+2≤σ')
    (hBlock:σ*(actualOldFineComplementRelativeGramConst432 J step.J κmin wcf/(step.L:ℝ)^2)≤1)
    (p:HistMomentum)(hp:∀i,(p i).im=0∧|(p i).re|≤Real.pi):
    let S:=actualOldDiagonalHistory432 steps
    let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' 0 C
    let F:=actualOrdinaryFstar S step row
    ∀u:HistTwo→ℂ,actualOldC3ResponseRangeLower432 step.J κmin σ'*
      actualHistVecNormSq432 (histDnext 2 p*ᵥu)≤
      actualHistVecQuad432 (actualC3FromDefect F 0 p) (histDnext 2 p*ᵥu):=by
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' 0 C
  let row0:=actualOldHistAdjacentRowConstants432 J step.J κmin 0 0 0 C
  let F:=actualOrdinaryFstar S step row
  let c:=actualOldNativeC3Z0Cost432 J step.J κmin D
  let b:=actualOldFineComplementRelativeGramConst432 J step.J κmin wcf/(step.L:ℝ)^2
  let m:=actualOldC3ResponseRangeLower432 step.J κmin σ'
  have hreal:ActualHistoryRealCube432 p:=fun i=>⟨(hp i).1,(hp i).2.trans_lt (by linarith [Real.pi_pos])⟩
  have hAO:ActualHistUniformAdmission432 step.J (steps++[step]):=
    actualHistUniformAdmissionSnoc432 J steps step hA hOdd hL hK hJK hKJ
  have hκO:∀s∈steps++[step],κmin≤s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hκ s hs
    · have he:s=step:=by simpa using hs
      subst s;exact hκs
  have hLo:∀s∈steps++[step],1<s.L:=fun s hs=>by have h:=(actualHistAdmissionWidths432 step.J (steps++[step]) hAO s hs).2.1;omega
  have hκo:∀s∈steps++[step],0<s.κ:=fun s hs=>hmin.trans_le (hκO s hs)
  have hHo:(actualRegularHsymbol O p).PosDef:=by
    dsimp [O,S];rw [←actualOldNativeHistorySnoc432]
    exact actualOldDiagonalHistoryHPosDefReal432 (steps++[step]) hLo hκo p hreal
  have hKo:(actualModifiedHinv O row.σout p).PosDef:=by
    dsimp [O,S,row];rw [←actualOldNativeHistorySnoc432]
    exact actualOldModifiedHistoryHinvPosDefReal432 (steps++[step]) hLo hκo σ' hσ' p hreal
  have hOM:(actualModifiedH O row.σout p).IsHermitian:=hKo.inv.1
  have hF0:=actualOldNativeZeroSigmaCpreUniformCap432 J steps step hA hJ hOdd hL hK hJK hKJ κmin hmin hκ hκs C D hD hDen
  let v0:=actualOldNativeCpreWidth432 J step.J κmin 0 0
  let w0:=actualOldNativeFstarUniformWidth432 J step.J κmin 0 0
  have hv0:0<v0:=hF0.1
  have hw0:0<w0:=(actualOldNativeFstarUniformDoubleBianchi432 J steps step hA hJ hOdd hL hK hJK hKJ κmin 0 0 0 hmin hκ hκs (by norm_num) (by norm_num) C).1
  have hp0v:p∈actualHistoryComplexBox432 v0:=fun i=>⟨(hp i).2.trans_lt (by linarith),by simp [(hp i).1,hv0]⟩
  have hp0w:p∈actualHistoryComplexBox432 w0:=fun i=>⟨(hp i).2.trans_lt (by linarith),by simp [(hp i).1,hw0]⟩
  have hF0entry:∀i j,‖actualC3FromDefect (actualOrdinaryFstar S step row0) 0 p i j‖≤
      actualOldNativeCpreCap432 J step.J κmin 0 0 D:=
    hF0.2.1 p hp0v
  have hc0:0≤actualOldNativeCpreCap432 J step.J κmin 0 0 D:=
    (norm_nonneg _).trans (hF0entry ⟨{0,1,2},by decide⟩ ⟨{0,1,2},by decide⟩)
  have hF0fact:histDnextStar 2 p*
      actualC3FromDefect (actualOrdinaryFstar S step row0) 0 p*histDnext 2 p=
      actualOrdinaryFstar S step row0 p:=
    actualOldNativeC3UniformLiteralFactor432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin 0 0 0 hmin hκ hκs (by norm_num) (by norm_num) C p hp0w
  have hZ0:(actualOrdinaryUnmodifiedZ0432 S step p+(c:ℂ) • actualOrdinaryCoarseComplementGram432 S step p).PosSemidef:=by
    have h:=actualOrdinaryUnmodifiedRelativeEntryLower432 S step row0 p (fun i=>(hp i).1) hHo.1 hHo.isUnit
      (by exact hF0fact) _ hc0 (by exact hF0entry)
    simpa only [c,actualOldNativeC3Z0Cost432,Complex.ofReal_mul] using h
  have hFine:((b:ℂ) • actualOrdinaryCoarseComplementGram432 S step p-
      actualOrdinaryFineComplementGram432 S step p).PosSemidef:=
    actualOldFineComplementUniformRelativeGram432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin hmin hκ hκs wcf hwcf hwU p hreal (fun i=>(hp i).2)
  have hsched:c+row.σfine*b+1≤row.σout:=by
    change c+σ*b+1≤σ'
    change c+2≤σ' at hSigma
    change σ*b≤1 at hBlock
    linarith
  have hbudget:=actualOrdinaryC3FineBudget432 S step row p c b (fun i=>(hp i).1) hHo.inv.1 hσ hsched hFine
  have hZ:=actualOrdinaryZstarCoarseLower432 S step row p c hZ0 hbudget
  have hR:=actualOldC3UniformResponsePSD432 step.J (steps++[step]) hAO (by omega)
    κmin σ' hmin hσ' hκO p hp
  have hR':let R:Matrix HistThree HistThree ℂ:=1+(row.σout:ℂ) • (histDnext 2 p*
      (actualRegularHsymbol O p)⁻¹*histDnextStar 2 p)
      ((1:Matrix HistThree HistThree ℂ)-(m:ℂ) • (Rᴴ*R)).PosSemidef:=by
    dsimp [O,S,row,m]
    rw [←actualOldNativeHistorySnoc432]
    exact hR
  have hFL:=actualOrdinaryC3FstarRangeLower432 S step row p (fun i=>(hp i).1)
    hHo.inv.1 hOM hKo.isUnit hZ m hR'
  let w:=actualOldNativeFstarUniformWidth432 J step.J κmin σ σ'
  have hw:0<w:=(actualOldNativeFstarUniformDoubleBianchi432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin σ σ' 0 hmin hκ hκs hσ hσ' C).1
  have hpw:p∈actualHistoryComplexBox432 w:=fun i=>⟨(hp i).2.trans_lt (by linarith),by simp [(hp i).1,hw]⟩
  have hF:=actualOldNativeC3UniformLiteralFactor432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin σ σ' 0 hmin hκ hκs hσ hσ' C p hpw
  change ∀u:HistTwo→ℂ,m*actualHistVecNormSq432 (histDnext 2 p*ᵥu)≤
    actualHistVecQuad432 (actualC3FromDefect F 0 p) (histDnext 2 p*ᵥu)
  intro u
  exact actualHistVecQuadRangeFromPSD432 _ m _
    (actualHistC3RangeLower432 F p (fun i=>(hp i).1) m hF hFL u)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeC3RangeFromOriginalBudgets432
