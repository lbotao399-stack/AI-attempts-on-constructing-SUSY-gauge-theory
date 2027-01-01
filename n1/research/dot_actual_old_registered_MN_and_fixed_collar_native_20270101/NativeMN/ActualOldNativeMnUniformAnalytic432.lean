import ActualOldNativeMnUniformEntry432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators Matrix.Norms.Elementwise
theorem actualOldNativeMnUniformDifferentiable432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (hσ':0≤σ')(B:ActualRootBounds)
    (p:HistMomentum)(hp:p∈actualHistoryComplexBox432 (actualOldNativeMnUniformWidth432 J step.J κmin σ' γ B))
    (a:Fin 4)(b:HistDoubledTwo):
    DifferentiableAt ℂ (fun q=>actualOrdinaryMn (actualOldDiagonalHistory432 steps) step
      (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ B) q a b) p:=by
  let K:=step.J
  let row:=actualOldHistAdjacentRowConstants432 J K κmin σ σ' γ B
  let next:=actualOldHistAdjacentRowConstants432 K K κmin σ' σ' γ B
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let w:=actualOldNativeMnUniformWidth432 J K κmin σ' γ B
  have hK1:1≤K:=by dsimp [K];omega
  have hAO:ActualHistUniformAdmission432 K (steps++[step]):=
    actualHistUniformAdmissionSnoc432 J steps step hA hOdd hL hK hJK hKJ
  have hκO:∀s∈steps++[step],κmin≤s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hκ s hs
    · have he:s=step:=by simpa using hs
      subst s;exact hκs
  have hnext:=actualOldHistAdjacentRowFineChoice432 K K κmin σ' σ' γ B hmin hσ'
  have hwO:w≤actualOldHistUniformContourWidth432 K κmin next:=(min_le_right _ _).trans (min_le_right _ _)
  have hn:(-p)∈actualHistoryComplexBox432 w:=by intro i;simpa using hp i
  have hJo:∀i j,DifferentiableAt ℂ (fun q=>actualJSymbol O row.σout row.cdout row.outRoot q i j) (-p):=by
    intro i j
    change DifferentiableAt ℂ (fun q=>actualJSymbol O next.σfine next.cdfine next.fineRoot q i j) (-p)
    dsimp [O,S];rw [←actualOldNativeHistorySnoc432]
    apply actualOldNativeJEntryDifferentiableAt432
    intro u v
    have hmem:=actualOldNativeThinBoxMono432 w _ hwO (-p) hn
    exact (actualOldDiagonalHistoryUniformEllDifferentiable432 K (steps++[step]) hAO hK1 κmin hmin hκO next hnext u v
      _ hmem).differentiableAt ((actualHistoryComplexBoxIsOpen432 _).mem_nhds hmem)
  simp only [actualOrdinaryMn,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,actualComplexSymbolDual,Matrix.transpose_apply]
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.fun_sum
  intro i _
  exact ((analyticAt_pi_iff.mp ((analyticAt_pi_iff.mp (actualHistD1starAnalyticAt432 p)) a)) i).differentiableAt.mul
    ((hJo b i).comp p differentiableAt_id.neg)
theorem actualOldNativeMnUniformLocalSeam432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin σ σ' γ:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (B:ActualRootBounds)(a:Fin 4)(b:HistDoubledTwo):
    Step17Source.Occupied.Marked.ActualPhysicalScalarLocalSeam432
      (fun p=>actualOrdinaryMn (actualOldDiagonalHistory432 steps) step
        (actualOldHistAdjacentRowConstants432 J step.J κmin σ σ' γ B) p a b)
      (actualOldNativeMnUniformWidth432 J step.J κmin σ' γ B):=by
  let K:=step.J
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  let row:=actualOldHistAdjacentRowConstants432 J K κmin σ σ' γ B
  let w:=actualOldNativeMnUniformWidth432 J K κmin σ' γ B
  have hAO:ActualHistUniformAdmission432 K (steps++[step]):=
    actualHistUniformAdmissionSnoc432 J steps step hA hOdd hL hK hJK hKJ
  have hκO:∀s∈steps++[step],κmin≤s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with hs|hs
    · exact hκ s hs
    · have he:s=step:=by simpa using hs
      subst s;exact hκs
  have hW:w≤actualOldHistUniformHWidth432 K κmin:=min_le_left _ _
  intro p i hp hq
  let q:=actualHistoryMomentumTranslate432 p (Pi.single i 1)
  have hpn:(-p)∈actualHistoryComplexBox432 w:=by intro j;simpa using hp j
  have hqn:(-q)∈actualHistoryComplexBox432 w:=by intro j;simpa using hq j
  have ht:actualHistoryMomentumTranslate432 (-q) (Pi.single i 1)=-p:=by
    funext j
    simp [q,actualHistoryMomentumTranslate432]
  have hH:actualRegularHsymbol O (-p)=actualRegularHsymbol O (-q):=by
    dsimp [O,S];rw [←actualOldNativeHistorySnoc432,←ht]
    apply (actualOldDiagonalHistoryUniformMetricAnalytic432 K (steps++[step]) hAO (by dsimp [K];omega) κmin hmin hκO).2.2.2
    · exact actualOldNativeThinBoxMono432 w _ hW (-q) hqn
    · rw [ht];exact actualOldNativeThinBoxMono432 w _ hW (-p) hpn
  have hJ:=actualOldNativeJSeam432 O row.σout row.cdout row.outRoot (-q) (Pi.single i 1) (by rw [ht];exact hH)
  rw [ht] at hJ
  change actualOrdinaryMn S step row q a b=actualOrdinaryMn S step row p a b
  unfold actualOrdinaryMn actualComplexSymbolDual
  rw [show histD1star q=histD1star p from actualOldNativeD1starPeriod432 p (Pi.single i 1),hJ]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMnUniformDifferentiable432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeMnUniformLocalSeam432
