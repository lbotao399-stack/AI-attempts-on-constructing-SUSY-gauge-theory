import ActualOrdinaryRegularDualColumnSymbol432
import ActualRegularHistoryPoleSeamAlgebra432

/-! Exact actual (8.17)–(8.18) meromorphic scalar rebind to the
literal regular A0 columns. The denominator hypotheses are the
true safe inherited/coarse momentum factors, not an assertion
at the harmonic pole. No uniform derivative/source claim. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def actualA0MerWeightDen432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum):ℂ:=
  ∑l:HistAlias step.L,
    let k:=histAliasMomentum step.L p l
    histLocalBoxPower step k*histLocalBoxPower step (-k)*histMeanGmer S k

def actualA0MerWeight432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L):ℂ:=
  let k:=histAliasMomentum step.L p l
  histLocalBoxPower step (-k)*histMeanGmer S k/actualA0MerWeightDen432 S step p

def actualA0MerCl432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L)(i:Fin 4):ℂ:=
  let k:=histAliasMomentum step.L p l
  histLocalBoxPower step (-k)*S.Gmer k i*histLine step.L k i*histLine step.L (-k) i/
    ((step.L:ℂ)^4*(actualOrdinaryPoleStep S step).Gmer p i)

theorem actualA0MeanGmerEq432 (S:ActualDiagonalPoleSplit)(k:HistMomentum):
    histMeanGmer S k=histMeanGhat S k/S.s k:=by
  unfold histMeanGmer histMeanGhat ActualDiagonalPoleSplit.Gmer
  rw [←Finset.sum_div]
  ring

/-- All actual nonprincipal aliases in Sh, principal once. -/
theorem actualA0MerWeightDenEq432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(hs:S.s (histScale step.L p)≠0):
    actualA0MerWeightDen432 S step p=
      (step.L:ℂ)^2*histVregular S step p/(actualOrdinaryPoleStep S step).s p:=by
  classical
  let l0:=histPrincipalAlias step.L step.hL
  let f:=fun l:HistAlias step.L=>
    let k:=histAliasMomentum step.L p l
    histLocalBoxPower step k*histLocalBoxPower step (-k)*histMeanGmer S k
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  have hsum:(∑l:HistAlias step.L,f l)=
      (∑l∈Finset.univ.erase l0,f l)+f l0:=
    (Finset.sum_erase_add _ _ (Finset.mem_univ l0)).symm
  change (∑l,f l)=_
  rw [hsum]
  change histSh S step p+f l0=_
  have hpf:histAliasMomentum step.L p l0=histScale step.L p:=
    histAliasPrincipalMomentum step.L step.hL p
  have hf:f l0=histLocalBoxPower step (histScale step.L p)*
      histLocalBoxPower step (-(histScale step.L p))*histMeanGmer S (histScale step.L p):=by
    simp [f,hpf]
  rw [hf,actualA0MeanGmerEq432]
  unfold histVregular
  change _=(step.L:ℂ)^2*
    (histLocalBoxPower step (histScale step.L p)*histLocalBoxPower step (-(histScale step.L p))*
        histMeanGhat S (histScale step.L p)+
      ((step.L:ℂ)^2*S.s (histScale step.L p))*histSh S step p/(step.L:ℂ)^2)/
       ((step.L:ℂ)^2*S.s (histScale step.L p))
  field_simp [hL,hs] <;> ring

theorem actualA0MerWeightSum432 (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(hD:actualA0MerWeightDen432 S step p≠0):
    (∑l:HistAlias step.L,
      histLocalBoxPower step (histAliasMomentum step.L p l)*actualA0MerWeight432 S step p l)=1:=by
  unfold actualA0MerWeight432
  simp_rw [←mul_div_assoc]
  rw [←Finset.sum_div]
  simp_rw [←mul_assoc]
  change actualA0MerWeightDen432 S step p/actualA0MerWeightDen432 S step p=1
  exact div_self hD

theorem actualA0MerWeightPrincipalEq432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hs:S.s (histScale step.L p)≠0)
    (hb:histLocalBoxPower step (histScale step.L p)≠0)
    (hv:histVregular S step p≠0):
    actualA0MerWeight432 S step p (histPrincipalAlias step.L step.hL)=
      (1/histLocalBoxPower step (histScale step.L p))*
        (1-(actualOrdinaryPoleStep S step).s p*histSh S step p/
          ((step.L:ℂ)^2*histVregular S step p)):=by
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  unfold actualA0MerWeight432
  dsimp only
  rw [histAliasPrincipalMomentum,actualA0MerWeightDenEq432 S step p hs,
    actualA0MeanGmerEq432]
  let k:=histScale step.L p
  let b:=histLocalBoxPower step k
  let br:=histLocalBoxPower step (-k)
  let g:=histMeanGhat S k
  let r:=histSh S step p
  let v:=histVregular S step p
  have hV:v=b*br*g+S.s k*r:=by
    unfold v histVregular
    change b*br*g+((step.L:ℂ)^2*S.s k)*r/(step.L:ℂ)^2=b*br*g+S.s k*r
    have h: (step.L:ℂ)^2≠0:=pow_ne_zero _ hL
    field_simp [h] <;> ring
  change br*(g/S.s k)/((step.L:ℂ)^2*v/((step.L:ℂ)^2*S.s k))=
    (1/b)*(1-((step.L:ℂ)^2*S.s k)*r/((step.L:ℂ)^2*v))
  have hk : S.s k≠0:=hs
  have hbb : b≠0:=hb
  have hvv : v≠0:=hv
  field_simp [hL,hk,hbb,hvv] <;> rw [hV] <;> ring

theorem actualA0MerClPrincipalEq432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(i:Fin 4)
    (hs:S.s (histScale step.L p)≠0)(hκ:step.κ≠0)
    (hb:histLocalBoxPower step (histScale step.L p)≠0)
    (hG:(actualOrdinaryPoleStep S step).Ghat p i≠0):
    actualA0MerCl432 S step p (histPrincipalAlias step.L step.hL) i=
      (1/histLocalBoxPower step (histScale step.L p))*
        (1-(actualOrdinaryPoleStep S step).s p*histOneStepRemainder S step p i/
          (actualOrdinaryPoleStep S step).Ghat p i):=by
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  unfold actualA0MerCl432
  rw [histAliasPrincipalMomentum]
  unfold ActualDiagonalPoleSplit.Gmer
  let k:=histScale step.L p
  let b:=histLocalBoxPower step k
  let br:=histLocalBoxPower step (-k)
  let g:=S.Ghat k i
  let a:=histOneStepNumerator S step p i
  let r:=histOneStepRemainder S step p i
  let go:=(actualOrdinaryPoleStep S step).Ghat p i
  have hGo:go=a+((step.L:ℂ)^2*S.s k)*r:=
    histOneStepGhatIdentity S step p i hκ
  have ha:a=(b*histLine step.L k i)*(br*histLine step.L (-k) i)*g/(step.L:ℂ)^2:=rfl
  change br*(g/S.s k)*histLine step.L k i*histLine step.L (-k) i/
      ((step.L:ℂ)^4*(go/((step.L:ℂ)^2*S.s k)))=
    (1/b)*(1-((step.L:ℂ)^2*S.s k)*r/go)
  have hk : S.s k≠0:=hs
  have hbb : b≠0:=hb
  have hgo : go≠0:=hG
  field_simp [hL,hk,hbb,hgo] at ha ⊢
  rw [hGo] <;> linear_combination -ha

/-- Exact first removable quotient of (8.18), literal actual
principal local box and one-step remainder. -/
theorem actualA0MerPrincipalQuotient432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(i:Fin 4)
    (hs:S.s (histScale step.L p)≠0)(hκ:step.κ≠0)
    (hb:histLocalBoxPower step (histScale step.L p)≠0)
    (hv:histVregular S step p≠0)
    (hG:(actualOrdinaryPoleStep S step).Ghat p i≠0):
    (actualA0MerWeight432 S step p (histPrincipalAlias step.L step.hL)-
     actualA0MerCl432 S step p (histPrincipalAlias step.L step.hL) i)/
      (actualOrdinaryPoleStep S step).s p=
    (histOneStepRemainder S step p i/(actualOrdinaryPoleStep S step).Ghat p i-
      histSh S step p/((step.L:ℂ)^2*histVregular S step p))/
      histLocalBoxPower step (histScale step.L p):=by
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  have hO:(actualOrdinaryPoleStep S step).s p≠0:=mul_ne_zero (pow_ne_zero _ hL) hs
  rw [actualA0MerWeightPrincipalEq432 S step p hs hb hv,
    actualA0MerClPrincipalEq432 S step p i hs hκ hb hG]
  field_simp [hL,hO,hb,hv,hG] <;> ring

/-- Exact second quotient of (8.18), no principal metric or
fictitious hard noise inserted. The formula algebra also holds
for the principal alias on the puncture, although only the
nonprincipal branch uses this representation. -/
theorem actualA0MerOtherQuotient432 (S:ActualDiagonalPoleSplit)
    (step:ActualOrdinaryHistoryStep)(p:HistMomentum)(l:HistAlias step.L)(i:Fin 4)
    (hs:S.s (histScale step.L p)≠0)
    (hv:histVregular S step p≠0)
    (hG:(actualOrdinaryPoleStep S step).Ghat p i≠0):
    (actualA0MerWeight432 S step p l-actualA0MerCl432 S step p l i)/
      (actualOrdinaryPoleStep S step).s p=
    let k:=histAliasMomentum step.L p l
    histLocalBoxPower step (-k)*
      (histMeanGmer S k/((step.L:ℂ)^2*histVregular S step p)-
       S.Gmer k i*histLine step.L k i*histLine step.L (-k) i/
          ((step.L:ℂ)^4*(actualOrdinaryPoleStep S step).Ghat p i)):=by
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  have hO:(actualOrdinaryPoleStep S step).s p≠0:=mul_ne_zero (pow_ne_zero _ hL) hs
  unfold actualA0MerWeight432 actualA0MerCl432
  rw [actualA0MerWeightDenEq432 S step p hs]
  rw [show (actualOrdinaryPoleStep S step).Gmer p i=
    (actualOrdinaryPoleStep S step).Ghat p i/(actualOrdinaryPoleStep S step).s p from rfl]
  field_simp [hL,hO,hv,hG] <;> ring

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualA0MerWeightDenEq432
#print axioms Step17Source.Occupied.HardTwo.actualA0MerPrincipalQuotient432
#print axioms Step17Source.Occupied.HardTwo.actualA0MerOtherQuotient432
