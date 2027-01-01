import ActualOldNativeNOutgoingUniform432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators
theorem actualOldNativeNOutgoingSeam432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (B:ActualRootBounds)(p:HistMomentum)(i:Fin 4)
    (hp:p∈actualHistoryComplexBox432 (actualOldNativeMnUniformWidth432 J step.J κmin σ' γ B))
    (hq:actualHistoryMomentumTranslate432 p (Pi.single i 1)∈
      actualHistoryComplexBox432 (actualOldNativeMnUniformWidth432 J step.J κmin σ' γ B)):
    let S:=actualOldDiagonalHistory432 steps
    let O:=actualOrdinaryPoleStep S step
    let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ B
    actualJSymbol O row.σout row.cdout row.outRoot (actualHistoryMomentumTranslate432 p (Pi.single i 1))=
      actualJSymbol O row.σout row.cdout row.outRoot p ∧
    actualJSymbol O row.σout row.cdout row.outRoot (-(actualHistoryMomentumTranslate432 p (Pi.single i 1)))=
      actualJSymbol O row.σout row.cdout row.outRoot (-p) ∧
    actualModifiedHinv O row.σout (actualHistoryMomentumTranslate432 p (Pi.single i 1))=
      actualModifiedHinv O row.σout p:=by
  let K:=step.J
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let row:=actualOldHistAdjacentRowConstants432 J K κmin σ σ' γ B
  let w:=actualOldNativeMnUniformWidth432 J K κmin σ' γ B
  let q:=actualHistoryMomentumTranslate432 p (Pi.single i 1)
  have hAO:ActualHistUniformAdmission432 K (steps++[step]):=
    actualHistUniformAdmissionSnoc432 J steps step hA hOdd hL hK hJK hKJ
  have hκO:∀s∈steps++[step],κmin≤s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hκ s hs
    · have he:s=step:=by simpa using hs
      subst s;exact hκs
  have hW:w≤actualOldHistUniformHWidth432 K κmin:=min_le_left _ _
  have hpn:(-p)∈actualHistoryComplexBox432 w:=by intro j;simpa using hp j
  have hqn:(-q)∈actualHistoryComplexBox432 w:=by intro j;simpa using hq j
  have ht:actualHistoryMomentumTranslate432 (-q) (Pi.single i 1)=-p:=by
    funext j
    simp [q,actualHistoryMomentumTranslate432]
  have hMetric:ActualOldRegularHistoryHLocalSeam432 (steps++[step]) (actualOldHistUniformHWidth432 K κmin):=
    (actualOldDiagonalHistoryUniformMetricAnalytic432 K (steps++[step]) hAO (by dsimp [K];omega) κmin hmin hκO).2.2.2
  have hH:actualRegularHsymbol O q=actualRegularHsymbol O p:=by
    dsimp [O,S];rw [←actualOldNativeHistorySnoc432]
    exact hMetric p i (actualOldNativeThinBoxMono432 w _ hW p hp) (actualOldNativeThinBoxMono432 w _ hW q hq)
  have hHn:actualRegularHsymbol O (-p)=actualRegularHsymbol O (-q):=by
    dsimp [O,S];rw [←actualOldNativeHistorySnoc432,←ht]
    exact hMetric (-q) i (actualOldNativeThinBoxMono432 w _ hW (-q) hqn) (by rw [ht];exact actualOldNativeThinBoxMono432 w _ hW (-p) hpn)
  have hJn:=actualOldNativeJSeam432 O row.σout row.cdout row.outRoot (-q) (Pi.single i 1) (by rw [ht];exact hHn)
  rw [ht] at hJn
  exact ⟨actualOldNativeJSeam432 O row.σout row.cdout row.outRoot p (Pi.single i 1) hH,
    hJn.symm,actualOldNativeModifiedInvSeam432 O row.σout p (Pi.single i 1) hH⟩
theorem actualOldNativeNOutgoingReality432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ':0≤σ')(B:ActualRootBounds)(p:HistMomentum)
    (hp:∀i,(p i).im=0∧|(p i).re|≤Real.pi):
    let S:=actualOldDiagonalHistory432 steps
    let O:=actualOrdinaryPoleStep S step
    let row:=actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ B
    actualJSymbol O row.σout row.cdout row.outRoot (-p)=
      (actualJSymbol O row.σout row.cdout row.outRoot p).map star∧
    actualModifiedHinv O row.σout (-p)=(actualModifiedHinv O row.σout p).map star:=by
  let K:=step.J
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let row:=actualOldHistAdjacentRowConstants432 J K κmin σ σ' γ B
  have hAO:ActualHistUniformAdmission432 K (steps++[step]):=
    actualHistUniformAdmissionSnoc432 J steps step hA hOdd hL hK hJK hKJ
  have hκO:∀s∈steps++[step],κmin≤s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hκ s hs
    · have he:s=step:=by simpa using hs
      subst s;exact hκs
  have hpN:ActualHistoryNumericalCube432 p:=fun i=>⟨(hp i).2.trans (by linarith),by simp [(hp i).1]⟩
  have hpR:=actualOldNumericalRealCompact432 p hpN (fun i=>(hp i).1)
  have hJD:=(actualOldAdjacentOutgoingJGramDual432 J steps step hA hOdd hL hK hJK hKJ
    κmin σ σ' γ hmin hκ hκs hσ' B p hpR).2.1
  constructor
  · ext i j
    exact congrArg (fun A:Matrix HistTwo HistDoubledTwo ℂ=>A j i) hJD
  · change actualModifiedHinv O σ' (-p)=(actualModifiedHinv O σ' p).map star
    dsimp [O,S];rw [←actualOldNativeHistorySnoc432]
    exact actualOldHistoryModifiedHinvReality432 (steps++[step])
      (fun s hs=>(actualHistAdmissionWidths432 K _ hAO s hs).1)
      (fun s hs=>by have h:=(actualHistAdmissionWidths432 K _ hAO s hs).2.1;omega)
      (fun s hs=>hmin.trans_le (hκO s hs)) σ' hσ' p (actualHistoryRealCompactInsideCube432 _ hpR)
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeNOutgoingSeam432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeNOutgoingReality432
