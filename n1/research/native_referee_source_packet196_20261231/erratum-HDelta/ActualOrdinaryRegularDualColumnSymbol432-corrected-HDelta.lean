import ActualHardTwoDiagonalHistorySymbol432

/-! Literal primary (8.17)–(8.22) ordinary stationary and dual
columns on the entire PRINCIPAL complex patch. Distinguish the
one-step numerator/remainder a_step,R_step from the cumulative
history pole split (whose rem includes inherited principal rem).
No external s' inverse in the regular columns; no manufactured
harmonic value by setting a meromorphic 0/0 to zero. Source only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped Matrix BigOperators

def histOneStepNumerator (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(i:Fin 4):ℂ:=
  histFilter step.L step.J (histScale step.L p) i*
  histFilterStar step.L step.J (histScale step.L p) i*S.Ghat (histScale step.L p) i/(step.L:ℂ)^2

def histOneStepRemainder (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(i:Fin 4):ℂ:=
  (∑l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
    let k:=histAliasMomentum step.L p l
    histFilter step.L step.J k i*histFilterStar step.L step.J k i*S.Gmer k i)/
    (step.L:ℂ)^4+(step.κ:ℂ)⁻¹

theorem histOneStepGhatIdentity (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(i:Fin 4)(hκ:step.κ≠0):
    (actualOrdinaryPoleStep S step).Ghat p i=
      histOneStepNumerator S step p i+(actualOrdinaryPoleStep S step).s p*
        histOneStepRemainder S step p i:=by
  have hLc:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  have hκc:(step.κ:ℂ)≠0:=by exact_mod_cast hκ
  simp only [ActualDiagonalPoleSplit.Ghat,actualOrdinaryPoleStep,histOneStepNumerator,
    histOneStepRemainder]
  field_simp [hLc,hκc]
  ring

def histD1 (p:HistMomentum):Matrix (HistFace 2) (Fin 4) ℂ:=
  fun I j=>∑a∈I.val,if I.val.erase a={j} then
    (-1:ℂ)^((I.val.filter (fun b=>b<a)).card)*histQ p a else 0

def histDnext (r:ℕ)(p:HistMomentum):Matrix (HistFace (r+1)) (HistFace r) ℂ:=
  fun I J=>∑a∈I.val,if I.val.erase a=J.val then
    (-1:ℂ)^((I.val.filter (fun b=>b<a)).card)*histQ p a else 0

def histD1star (p:HistMomentum):Matrix (Fin 4) (HistFace 2) ℂ:=(histD1 (-p))ᵀ

def histDnextStar (r:ℕ)(p:HistMomentum):Matrix (HistFace r) (HistFace (r+1)) ℂ:=
  (histDnext r (-p))ᵀ

def histLocalBoxPower (step:ActualOrdinaryHistoryStep)(k:HistMomentum):ℂ:=
  histBox step.L k^step.J

def histF2Entry (step:ActualOrdinaryHistoryStep)(k:HistMomentum)(I:HistFace 2):ℂ:=
  histLocalBoxPower step k*∏i∈I.val,histLine step.L k i

def histF1Diag (step:ActualOrdinaryHistoryStep)(k:HistMomentum):
    Matrix (Fin 4) (Fin 4) ℂ:=Matrix.diagonal (histFilter step.L step.J k)

def histF2Diag (step:ActualOrdinaryHistoryStep)(k:HistMomentum):
    Matrix (HistFace 2) (HistFace 2) ℂ:=Matrix.diagonal (histF2Entry step k)

def histF2InvDiag (step:ActualOrdinaryHistoryStep)(k:HistMomentum):
    Matrix (HistFace 2) (HistFace 2) ℂ:=Matrix.diagonal (fun I=>(histF2Entry step k I)⁻¹)

def histMeanGhat (S:ActualDiagonalPoleSplit)(p:HistMomentum):ℂ:=
  (∑i:Fin 4,S.Ghat p i)/4
def histMeanGmer (S:ActualDiagonalPoleSplit)(p:HistMomentum):ℂ:=
  (∑i:Fin 4,S.Gmer p i)/4

def histSh (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(p:HistMomentum):ℂ:=
  ∑l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
    let k:=histAliasMomentum step.L p l
    histLocalBoxPower step k*histLocalBoxPower step (-k)*histMeanGmer S k

def histVregular (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(p:HistMomentum):ℂ:=
  let k:=histScale step.L p
  histLocalBoxPower step k*histLocalBoxPower step (-k)*histMeanGhat S k+
    (actualOrdinaryPoleStep S step).s p*histSh S step p/(step.L:ℂ)^2

/-- Actual regular A0 principal column, (8.17)–(8.19). -/
def actualA0PrincipalSymbol (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum):Matrix (Fin 4) (Fin 4) ℂ:=
  let O:=actualOrdinaryPoleStep S step
  let k:=histScale step.L p
  fun i j=>
    (if i=j then S.Ghat k i*histFilterStar step.L step.J k i/
      ((step.L:ℂ)^2*O.Ghat p i) else 0)+
    histQ k i*
      ((histOneStepRemainder S step p i/O.Ghat p i-
      histSh S step p/((step.L:ℂ)^2*histVregular S step p))/histLocalBoxPower step k)*
    histQstar p j/(O.Ghat p j*actualRegularHscalar O p)

/-- Actual regular A0 nonprincipal column. Gmer is evaluated only
at the admitted nonprincipal aliases; external s' is a numerator. -/
def actualA0NonprincipalSymbol (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L):Matrix (Fin 4) (Fin 4) ℂ:=
  let O:=actualOrdinaryPoleStep S step
  let k:=histAliasMomentum step.L p l
  fun i j=>
    (if i=j then S.Gmer k i*histFilterStar step.L step.J k i*O.s p/
      ((step.L:ℂ)^4*O.Ghat p i) else 0)+
    histQ k i*histLocalBoxPower step (-k)*
      (histMeanGmer S k/((step.L:ℂ)^2*histVregular S step p)-
       S.Gmer k i*histLine step.L k i*histLine step.L (-k) i/
          ((step.L:ℂ)^4*O.Ghat p i))*
    histQstar p j/(O.Ghat p j*actualRegularHscalar O p)

def actualRegularA0Alias (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L):Matrix (Fin 4) (Fin 4) ℂ:=
  if l=histPrincipalAlias step.L step.hL then actualA0PrincipalSymbol S step p
    else actualA0NonprincipalSymbol S step p l

/-- Exact regular diagonal metric difference HΔ indexed by the
actual sorted two-face i<j. a_step and R_step, NEVER cumulative rem. -/
def actualHDeltaEntry (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(I:HistFace 2):ℂ:=
  let O:=actualOrdinaryPoleStep S step
  actualRegularHentry S (histScale step.L p) I*
    ∑i∈I.val,∑j∈I.val,if i<j then
      (histOneStepRemainder S step p i*O.Ghat p j+
       histOneStepNumerator S step p i*histOneStepRemainder S step p j)/
        (O.Ghat p i*O.Ghat p j) else 0

def actualHDelta (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum):Matrix (HistFace 2) (HistFace 2) ℂ:=
  Matrix.diagonal (actualHDeltaEntry S step p)

def actualY0Regular (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(p:HistMomentum):ℂ:=
  let O:=actualOrdinaryPoleStep S step
  let k:=histScale step.L p
  histLocalBoxPower step k*histLocalBoxPower step (-k)*
    actualRegularHscalar O p/actualRegularHscalar S k

/-- Actual (8.22) harmonic-regular principal T column. -/
def actualTPrincipalSymbol (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum):Matrix (HistFace 2) (HistFace 2) ℂ:=
  let O:=actualOrdinaryPoleStep S step
  let k:=histScale step.L p
  (actualY0Regular S step p/(step.L:ℂ)^4) • histF2Diag step (-k)+
  (actualHDelta S step p*histF2InvDiag step k*histD1 p*Matrix.diagonal (O.Ghat p)-
   actualRegularHsymbol S k*histF2InvDiag step k*histD1 p*
     Matrix.diagonal (histOneStepRemainder S step p))*histD1star p

/-- Exact nonprincipal dual T with BOTH L^-4 factors in the
complementary term, as primary after (8.21) explicitly states. -/
def actualTNonprincipalSymbol (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L):Matrix (HistFace 2) (HistFace 2) ℂ:=
  let O:=actualOrdinaryPoleStep S step
  let k:=histAliasMomentum step.L p l
  let ρ:=S.s k^2*actualRegularHscalar S k
  (1/(step.L:ℂ)^4) •
    (actualRegularHsymbol S k*histD1 k*Matrix.diagonal (S.Gmer k)*
      histF1Diag step (-k)*histD1star p)+
  (histLocalBoxPower step k*histLocalBoxPower step (-k)/((step.L:ℂ)^8*ρ)) •
    (histF2Diag step (-k)*
      ((O.s p^2*actualRegularHscalar O p) • (1:Matrix (HistFace 2) (HistFace 2) ℂ)-
       (O.s p*actualRegularHscalar O p) •
        (actualRegularHsymbol O p*histD1 p*Matrix.diagonal (O.Ghat p)*histD1star p)))

def actualRegularTAlias (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(l:HistAlias step.L):Matrix (HistFace 2) (HistFace 2) ℂ:=
  if l=histPrincipalAlias step.L step.hL then actualTPrincipalSymbol S step p
    else actualTNonprincipalSymbol S step p l

theorem histD1_zero:histD1 0=0:=by
  ext I j
  simp [histD1,histQ]

theorem actualA0PrincipalAtZero (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (h:PoleNormalizedAtZero S):
    actualA0PrincipalSymbol S step 0=(1/(step.L:ℂ)) • (1:Matrix (Fin 4) (Fin 4) ℂ):=by
  have ho:=actualOrdinaryPoleNormalized S step h
  have hg:∀i,S.Ghat 0 i=1:=by intro i; simp [ActualDiagonalPoleSplit.Ghat,h.hs,h.ha i]
  have hgo:∀i,(actualOrdinaryPoleStep S step).Ghat 0 i=1:=by
    intro i; simp [ActualDiagonalPoleSplit.Ghat,ho.hs,ho.ha i]
  have hk:histScale step.L 0=0:=by funext i; simp [histScale]
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  ext i j
  by_cases hij:i=j <;>
    simp [actualA0PrincipalSymbol,hk,hg,hgo,histFilterStar,histFilter,histLocalBoxPower,
      histBox_zero step.L step.hL,histLine_zero,histQ,histQstar,Matrix.one_apply,hij] <;>
    field_simp [hL] <;> ring

/-- Principal T has correct harmonic value directly from regular
formula: both d1' terms vanish and f2*=(L²)I. -/
theorem actualTPrincipalAtZero (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (h:PoleNormalizedAtZero S):
    actualTPrincipalSymbol S step 0=(1/(step.L:ℂ)^2) •
      (1:Matrix (HistFace 2) (HistFace 2) ℂ):=by
  have ho:=actualOrdinaryPoleNormalized S step h
  have hg:∀i,S.Ghat 0 i=1:=by intro i; simp [ActualDiagonalPoleSplit.Ghat,h.hs,h.ha i]
  have hgo:∀i,(actualOrdinaryPoleStep S step).Ghat 0 i=1:=by
    intro i; simp [ActualDiagonalPoleSplit.Ghat,ho.hs,ho.ha i]
  have hs:actualRegularHscalar S 0=1:=by simp [actualRegularHscalar,h.hb,histQ,histQstar,hg]
  have hso:actualRegularHscalar (actualOrdinaryPoleStep S step) 0=1:=by
    simp [actualRegularHscalar,ho.hb,histQ,histQstar,hgo]
  have hk:histScale step.L 0=0:=by funext i; simp [histScale]
  have hL:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  have hf:∀I:HistFace 2,histF2Entry step 0 I=(step.L:ℂ)^2:=by
    intro I
    simp [histF2Entry,histLocalBoxPower,histBox_zero step.L step.hL,
      histLine_zero,Finset.prod_const,I.property]
  have hd:histD1star 0=0:=by simp [histD1star,histD1_zero]
  ext I J
  by_cases hij:I=J <;>
    simp [actualTPrincipalSymbol,actualY0Regular,hk,hs,hso,
      histF2Diag,hf,histLocalBoxPower,histBox_zero step.L step.hL,
      histD1_zero,hd,Matrix.diagonal_apply,Matrix.one_apply,hij] <;>
    field_simp [hL] <;> ring

/-- Nonprincipal harmonic zero follows from the actual filter zeros,
not a fake cancellation of a principal meromorphic denominator. -/
theorem actualNonprincipalHarmonicZero (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (l:HistAlias step.L)(hB:histLocalBoxPower step (-(histAliasMomentum step.L 0 l))=0):
    actualA0NonprincipalSymbol S step 0 l=0 ∧ actualTNonprincipalSymbol S step 0 l=0:=by
  have hb0:histBox step.L (-(histAliasMomentum step.L 0 l))^step.J=0:=hB
  have hf:histF1Diag step (-(histAliasMomentum step.L 0 l))=0:=by
    ext i j
    by_cases hij:i=j <;> simp [histF1Diag,histFilter,hb0,Matrix.diagonal_apply,hij]
  have hf2:histF2Diag step (-(histAliasMomentum step.L 0 l))=0:=by
    ext i j
    by_cases hij:i=j <;> simp [histF2Diag,histF2Entry,hB,Matrix.diagonal_apply,hij]
  constructor
  · ext i j
    simp [actualA0NonprincipalSymbol,histFilterStar,histFilter,histLocalBoxPower,hb0]
  · simp [actualTNonprincipalSymbol,hf,hf2]

#print axioms histOneStepGhatIdentity
#print axioms histD1_zero
#print axioms actualA0PrincipalAtZero
#print axioms actualTPrincipalAtZero
#print axioms actualNonprincipalHarmonicZero
end Step17Source.Occupied.HardTwo
