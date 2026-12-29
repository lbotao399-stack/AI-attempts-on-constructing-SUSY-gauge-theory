import XuGap.ActualCommonRNFiberScalarLine
noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate ENNReal BigOperators
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (hP:ActualCentralPVMCyclicSimple (F:=F) p)
  (w:ℕ→H) (h0:w 0=F.vacuum)
  (v:ℕ→H) (e:ℕ→ℕ) (he:∀ n,w (e n)=S.cut 0 (v n))

include hDense hGround hTrans hP h0 he in
/-- Simultaneous rank-one scalar equations on the actual constructed
RN Gram fibers for a countable family of original projected words.
The roster explicitly contains their literal E projections. -/
theorem actualRNProjectedRoster_scalarLine:
    ∃ c:ℕ→Lp ℂ 2 (actualCommonCenterMeasure p P),
      (∀ n,actualRNScalarGroundMap p P (c n)=S.cut 0 (v n)) ∧
      ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      ∀ n:ℕ,
      let G:=fun i j=>actualCommonCentralRNGram p P (w i) (w j) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      actualGramFiberBasis G h.1 h.2 (e n)=c n l • actualGramFiberBasis G h.1 h.2 0:=by
  choose c hc hm hn using (fun n=>actualRNProjectedWord_rankOneGram p P hDense hGround hTrans hP (v n))
  refine ⟨c,hc,?_⟩
  have hDiag:∀ n:ℕ,actualCommonCentralRNGram p P (w (e n)) (w (e n))=ᵐ[actualCommonCenterMeasure p P]
      (fun l=>‖c n l‖^2:Λ→ℂ):=by
    intro n
    rw [he n]
    filter_upwards [actualCommonRNGram_diagonal p P hDense hGround hTrans (S.cut 0 (v n)),hn n] with l h1 h2
    change actualCommonCentralRNGram p P (S.cut 0 (v n)) (S.cut 0 (v n)) l=(actualCommonCentralRN p P (S.cut 0 (v n)) l:ℂ) at h1
    change actualCommonCentralRN p P (S.cut 0 (v n)) l=‖c n l‖^2 at h2
    rw [h1,h2,Complex.ofReal_pow]
  have hallD:=ae_all_iff.2 hDiag
  have hallM:=ae_all_iff.2 hm
  filter_upwards [hallD,hallM,actualCommonRNGram_vacuum_normalized p P hDense hGround hTrans] with l hD hM hV
  intro h n
  dsimp only
  apply actualGramFiber_scalarLine
  · rwa [h0]
  · rw [h0,he n]
    exact hM n
  · exact hD n

#print axioms XuGap.actualRNProjectedRoster_scalarLine
end XuGap
