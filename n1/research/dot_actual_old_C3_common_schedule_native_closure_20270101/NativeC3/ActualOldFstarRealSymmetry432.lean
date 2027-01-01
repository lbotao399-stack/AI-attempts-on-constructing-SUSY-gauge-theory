import ActualOldSignedFstarReal432

/-! Actual old Fstar symmetry receipts consumed by the literal signed
three-form completion. The signed receiver is valid on entire actual
real cube. Reverse conjugation uses actual every-alias T analytic dual
and true positive inherited modified metrics, not complex Hermitian
symmetry away from real momentum. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix ComplexOrder MatrixOrder

theorem actualOldBareFstarSignedCovariance432 (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (row:ActualOrdinaryRowConstants)(σ:HistSignedCoord)
    (hL:∀s∈steps,1<s.L)(hκ:∀s∈steps,0<s.κ)(hodd:∀s∈steps,s.L%2=1)
    (hL':1<step.L)(hκ':0<step.κ)(hodd':step.L%2=1)(hJ:0<step.J)
    (hσo:0≤row.σout)
    (p:HistMomentum)(hp:ActualHistoryRealCube432 p):
    let S:=actualOldDiagonalHistory432 steps
    (histCohomologicalAction 2 σ p)⁻¹*actualOrdinaryFstar S step row (histSignedMomentum σ p)*
      histCohomologicalAction 2 σ p=actualOrdinaryFstar S step row p:=by
  dsimp only
  rw [Matrix.mul_assoc,actualOldSignedBareFstarReal432 steps step row σ hL hκ hodd hL' hκ' hodd' hJ hσo p hp,
    ←Matrix.mul_assoc,actualHistCohomologicalInverse432,actualHistCohomologicalSharpMul432,Matrix.one_mul]

theorem actualOldRealFstarHermitian432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hA:ActualHistUniformAdmission432 J steps)(hOdd:step.L%2=1)(hL:3≤step.L)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκ':κmin≤step.κ)
    (hσf:0≤row.σfine)(hσo:0≤row.σout)(p:HistMomentum)(hp:ActualHistoryNumericalCube432 p)
    (hr:∀i,(p i).im=0):
    (actualOrdinaryFstar (actualOldDiagonalHistory432 steps) step row p).IsHermitian:=by
  let S:=actualOldDiagonalHistory432 steps
  let O:=actualOrdinaryPoleStep S step
  have hLs:∀s∈steps,1<s.L:=fun s hs=>by have hh:=(actualHistAdmissionWidths432 J steps hA s hs).2.1;omega
  have hκs:∀s∈steps,0<s.κ:=fun s hs=>hmin.trans_le (hκ s hs)
  have hpReal:=actualHistoryRealCompactInsideCube432 _ (actualOldNumericalRealCompact432 p hp hr)
  have hLa:∀s∈steps++[step],1<s.L:=by
    intro s hs
    rcases List.mem_append.mp hs with h|h
    · exact hLs s h
    · have he:s=step:=by simpa using h
      subst s;omega
  have hκa:∀s∈steps++[step],0<s.κ:=by
    intro s hs
    rcases List.mem_append.mp hs with h|h
    · exact hκs s h
    · have he:s=step:=by simpa using h
      subst s;exact hmin.trans_le hκ'
  have hs:actualOldDiagonalHistory432 (steps++[step])=O:=actualOldHistorySnoc432 steps step
  have hK:∀l:HistAlias step.L,(actualModifiedHinv S row.σfine (histAliasMomentum step.L p l)).IsHermitian:=fun l=>
    (actualOldModifiedHistoryHinvPosDefReal432 steps hLs hκs row.σfine hσf _
      (actualHistoryAliasRealCube432 step.L step.hL p hpReal l)).1
  have hKo:(actualModifiedHinv O row.σout p).IsHermitian:=by
    rw [←hs]
    exact (actualOldModifiedHistoryHinvPosDefReal432 (steps++[step]) hLa hκa row.σout hσo p hpReal).1
  have hHo:(actualModifiedH O row.σout p).IsHermitian:=hKo.inv
  have hD:(histD1star p)ᴴ=histD1 p:=by
    have h:=actualHistD1ReverseConj432 p hr
    ext i j
    simp [histD1star,Matrix.conjTranspose_apply,h]
  have hDs:histD1star p=(histD1 p)ᴴ:=by
    rw [←hD,Matrix.conjTranspose_conjTranspose]
  have hGram:(actualTMetricGram S step row p).IsHermitian:=by
    unfold actualTMetricGram
    have hSum:(∑l:HistAlias step.L,
      actualRegularTAliasDual S step p l*actualModifiedHinv S row.σfine (histAliasMomentum step.L p l)*
        actualRegularTAlias S step p l).IsHermitian:=by
      rw [Matrix.IsHermitian,Matrix.conjTranspose_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [actualOldUniformTAliasReality432 J steps step hA hOdd hL κmin hmin hκ hκ' p hp hr l]
      exact Matrix.isHermitian_conjTranspose_mul_mul _ (hK l)
    apply hSum.smul
    unfold IsSelfAdjoint
    simp
  have hNoise:(histD1 p*histD1star p).IsHermitian:=by
    rw [hDs]
    exact Matrix.isHermitian_mul_conjTranspose_self _
  have hNoise':((step.κ:ℂ)⁻¹ • (histD1 p*histD1star p)).IsHermitian:=by
    apply hNoise.smul
    unfold IsSelfAdjoint
    simp
  have hZ:(actualOrdinaryZstar S step row p).IsHermitian:=(hKo.sub hGram).sub hNoise'
  change (actualModifiedH O row.σout p*actualOrdinaryZstar S step row p*actualModifiedH O row.σout p).IsHermitian
  have hRes:=Matrix.isHermitian_conjTranspose_mul_mul (actualModifiedH O row.σout p) hZ
  rw [hHo] at hRes
  exact hRes

theorem actualOldRealFstarReverse432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hA:ActualHistUniformAdmission432 J steps)(hOdd:step.L%2=1)(hL:3≤step.L)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκ':κmin≤step.κ)
    (hσf:0≤row.σfine)(hσo:0≤row.σout)(p:HistMomentum)(hp:ActualHistoryNumericalCube432 p)(hr:∀i,(p i).im=0):
    (actualOrdinaryFstar (actualOldDiagonalHistory432 steps) step row (-p)).map star=
      actualOrdinaryFstar (actualOldDiagonalHistory432 steps) step row p:=by
  have hEven:ActualHistoryEvenSplit432 (actualOldDiagonalHistory432 steps):=
    actualHistoryEvenSplitFold432 actualOldBarePoleSplit432 steps actualOrdinaryBareEvenSplit432
      (fun s hs=>(actualHistAdmissionWidths432 J steps hA s hs).1)
  have hS:=actualCorrectedFstarSharp432 (actualOldDiagonalHistory432 steps) step row hEven hOdd p
  have hH:=actualOldRealFstarHermitian432 J steps step row hA hOdd hL κmin hmin hκ hκ' hσf hσo p hp hr
  have hT:=congrArg Matrix.transpose hS
  rw [Matrix.transpose_transpose] at hT
  rw [hT]
  exact hH

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldBareFstarSignedCovariance432
#print axioms Step17Source.Occupied.HardTwo.actualOldRealFstarReverse432
