import ActualOrdinaryDualMeromorphicExpansion432

/-! Exact actual principal meromorphic/regular T equality from
literal G' recursion, signed filter exterior identity and corrected
incoming-metric Hdelta. No generic stationary-row hypothesis.
Safe actual punctured principal factors only; harmonic is supplied
by original regular theorem. Source-only, no native replay. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

theorem actualOrdinaryMerTPrincipal432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hκ:step.κ≠0)(hs:S.s (histScale step.L p)≠0)
    (hh:actualRegularHscalar S (histScale step.L p)≠0)
    (hho:actualRegularHscalar (actualOrdinaryPoleStep S step) p≠0)
    (hg:∀i,S.Ghat (histScale step.L p) i≠0)
    (hgo:∀i,(actualOrdinaryPoleStep S step).Ghat p i≠0)
    (hF:∀I,histF2Entry step (histScale step.L p) I≠0):
    actualRegularTAlias S step p (histPrincipalAlias step.L step.hL)=
      actualOrdinaryMerT432 S step p (histPrincipalAlias step.L step.hL):=by
  let k:=histScale step.L p
  let O:=actualOrdinaryPoleStep S step
  let hf:=actualRegularHsymbol S k
  let ho:=actualRegularHsymbol O p
  let F:=histF2Diag step k
  let Fr:=histF2Diag step (-k)
  let Fi:=histF2InvDiag step k
  let f:=histF1Diag step k
  let fr:=histF1Diag step (-k)
  let D:=histD1 p
  let Dr:=histD1star p
  let Dl:=histD1 k
  let G:=actualHistGmerDiag432 O p
  let Gh:=actualHistGhatDiag432 O p
  let R:=Matrix.diagonal (histOneStepRemainder S step p)
  let A:=actualHDelta S step p
  let c:ℂ:=1/(step.L:ℂ)^4
  let y:=actualY0Regular S step p/(step.L:ℂ)^4
  let s:=O.s p
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  have hsn:s≠0:=mul_ne_zero (pow_ne_zero _ hL) hs
  have hFilter:F*Dl=D*f:=by
    exact actualOrdinaryExteriorFilterForward432 step k p (actualHistLineQChain432 step.L step.hL p)
  have hInv:Fi*F=1:=actualOrdinaryPrincipalF2Inverse432 step k hF
  have hDl:Dl=Fi*D*f:=by
    calc
      Dl=(Fi*F)*Dl:=by rw [hInv,Matrix.one_mul]
      _=Fi*(F*Dl):=by rw [Matrix.mul_assoc]
      _=Fi*D*f:=by rw [hFilter,Matrix.mul_assoc]
  have hCov:c • (f*actualHistGmerDiag432 S k*fr)=G-R:=
    actualOrdinaryPrincipalFilterCovariance432 S step p hκ hs
  have hMetric:s • A=hf-y • (F*Fr*ho):=
    actualOrdinaryPrincipalMetricDifferenceMatrix432 S step p hκ hh hho hg hgo
  have hCancel:(F*Fr*ho)*Fi=Fr*ho:=
    actualOrdinaryPrincipalF2MetricCancel432 O step p k hF
  have hLeft:(s • A)*Fi=hf*Fi-y • (Fr*ho):=by
    rw [hMetric,Matrix.sub_mul,Matrix.smul_mul,hCancel]
  have hG:G=s⁻¹ • Gh:=actualHistGmerDiagEq432 O p
  unfold actualRegularTAlias
  rw [if_pos rfl]
  unfold actualOrdinaryMerT432
  rw [histAliasPrincipalMomentum]
  change y • Fr+(A*Fi*D*Gh-hf*Fi*D*R)*Dr =
    c • (hf*Dl*actualHistGmerDiag432 S k*fr*Dr)+
      (histLocalBoxPower step k*histLocalBoxPower step (-k)/
        ((step.L:ℂ)^8*actualOrdinaryMerRhoT432 S k)) •
        (Fr*(actualOrdinaryMerRhoT432 O p • (1-ho*D*G*Dr)))
  rw [Matrix.mul_smul,smul_smul,actualOrdinaryMerTPrincipalFactor432 S step p hs hh,hDl]
  symm
  calc
    _=hf*Fi*D*(c • (f*actualHistGmerDiag432 S k*fr))*Dr+
        y • (Fr*(1-ho*D*G*Dr)):=by simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]
                                  <;> rfl
    _=hf*Fi*D*(G-R)*Dr+y • (Fr*(1-ho*D*G*Dr)):=by rw [hCov]
    _=y • Fr+(hf*Fi-y • (Fr*ho))*D*G*Dr-hf*Fi*D*R*Dr:=by
      simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,smul_sub,Matrix.smul_mul]
      noncomm_ring
      simp only [Matrix.mul_assoc]
    _=y • Fr+((s • A)*Fi)*D*G*Dr-hf*Fi*D*R*Dr:=by rw [hLeft]
    _=y • Fr+(A*Fi*D*Gh)*Dr-hf*Fi*D*R*Dr:=by
      rw [hG]
      simp only [Matrix.mul_smul,Matrix.smul_mul,smul_smul]
      rw [inv_mul_cancel₀ hsn,one_smul]
    _=y • Fr+(A*Fi*D*Gh-hf*Fi*D*R)*Dr:=by rw [Matrix.sub_mul]; abel

/-- Full true regular T rebind on the actual safe punctured domain. -/
theorem actualOrdinaryMerTAllAlias432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)
    (hκ:step.κ≠0)(hs:S.s (histScale step.L p)≠0)
    (hh:actualRegularHscalar S (histScale step.L p)≠0)
    (hho:actualRegularHscalar (actualOrdinaryPoleStep S step) p≠0)
    (hg:∀i,S.Ghat (histScale step.L p) i≠0)
    (hgo:∀i,(actualOrdinaryPoleStep S step).Ghat p i≠0)
    (hF:∀I,histF2Entry step (histScale step.L p) I≠0):
    actualRegularTAlias S step p l=actualOrdinaryMerT432 S step p l:=by
  by_cases h:l=histPrincipalAlias step.L step.hL
  · subst l
    exact actualOrdinaryMerTPrincipal432 S step p hκ hs hh hho hg hgo hF
  · apply actualOrdinaryMerTNonprincipal432 S step p l h
    have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
    exact mul_ne_zero (pow_ne_zero _ hL) hs

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryMerTPrincipal432
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryMerTAllAlias432
