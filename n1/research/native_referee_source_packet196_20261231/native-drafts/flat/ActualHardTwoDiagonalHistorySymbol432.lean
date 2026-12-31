import OriginalCumulativeMetricRegularization851
import Mathlib.Tactic

/-! Original actual hard-two initial diagonal pole split and subsequent
ordinary noisy history. Complex momentum is typed literally. All
principal remainders are pole-free formulas with nonprincipal aliases
only; Gmer is used only away from its pole. Regular H has explicit
harmonic value from the actual normalized history. Source only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

abbrev HistMomentum:=Fin 4→ℂ
abbrev HistAlias (L:ℕ):=Fin 4→Fin L
abbrev HistFace (r:ℕ):={I:Finset (Fin 4)//I.card=r}

def histScale (L:ℕ)(p:HistMomentum):HistMomentum:=fun i=>p i/(L:ℂ)
def histQ (p:HistMomentum)(i:Fin 4):ℂ:=Complex.exp (Complex.I*p i)-1
def histQstar (p:HistMomentum)(i:Fin 4):ℂ:=histQ (-p) i
def histDelta (p:HistMomentum):ℂ:=∑i,histQ p i*histQstar p i

def histPrincipalAlias (L:ℕ)(hL:0<L):HistAlias L:=
  fun _=>⟨(L-1)/2,by omega⟩

/-- Centered ordinary alias (hard L=2 center0, all16 aliases).
Offset subtraction in complex coordinates, never saturated Nat. -/
def histAliasMomentum (L:ℕ)(p:HistMomentum)(l:HistAlias L):HistMomentum:=
  fun i=>(p i+(2*Real.pi:ℂ)*((l i).val-(((L-1)/2:ℕ):ℂ)))/(L:ℂ)

def histLine (L:ℕ)(p:HistMomentum)(i:Fin 4):ℂ:=
  ∑j:Fin L,Complex.exp (Complex.I*((j.val:ℕ):ℂ)*p i)

def histBox (L:ℕ)(p:HistMomentum):ℂ:=
  ∏i:Fin 4,(∑j:Fin L,Complex.exp
    (Complex.I*((j.val:ℂ)-(((L-1)/2:ℕ):ℂ))*p i))/(L:ℂ)

def histFilter (L J:ℕ)(p:HistMomentum)(i:Fin 4):ℂ:=
  histBox L p^J*histLine L p i

def histFilterStar (L J:ℕ)(p:HistMomentum)(i:Fin 4):ℂ:=
  histFilter L J (-p) i

structure ActualDiagonalPoleSplit where
  s:HistMomentum→ℂ
  b:HistMomentum→ℂ
  a:HistMomentum→Fin 4→ℂ
  rem:HistMomentum→Fin 4→ℂ

def ActualDiagonalPoleSplit.Ghat (S:ActualDiagonalPoleSplit)(p:HistMomentum)(i:Fin 4):ℂ:=
  S.a p i+S.s p*S.rem p i

/-- Meromorphic value away from s=0. No use of Lean division by zero
as a physical harmonic prescription. -/
def ActualDiagonalPoleSplit.Gmer (S:ActualDiagonalPoleSplit)(p:HistMomentum)(i:Fin 4):ℂ:=
  S.Ghat p i/S.s p

/-- Actual hard2 initial free physical relative reduction, no κ_h
noise term and all nonprincipal hard aliases retained exactly once. -/
def actualHardTwoPoleSplit:ActualDiagonalPoleSplit where
  s p:=4*histDelta (histScale 2 p)
  b _:=1
  a p i:=histLine 2 (histScale 2 p) i*histLine 2 (-histScale 2 p) i/4
  rem p i:= (∑l∈Finset.univ.erase (histPrincipalAlias 2 (by decide)),
    let k:=histAliasMomentum 2 p l
    histLine 2 k i*histLine 2 (-k) i/histDelta k)/16

structure ActualOrdinaryHistoryStep where
  L:ℕ
  hL:0<L
  J:ℕ
  κ:ℝ

/-- Actual (8.9) recursion split BEFORE evaluating a principal pole,
including one genuine new soft-noise covariance. -/
def actualOrdinaryPoleStep (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep):
    ActualDiagonalPoleSplit where
  s p:=(step.L:ℂ)^2*S.s (histScale step.L p)
  b p:=S.b (histScale step.L p)*histBox step.L (histScale step.L p)^step.J
  a p i:=histFilter step.L step.J (histScale step.L p) i*
    histFilterStar step.L step.J (histScale step.L p) i*S.a (histScale step.L p) i/(step.L:ℂ)^2
  rem p i:=
    (histFilter step.L step.J (histScale step.L p) i*
      histFilterStar step.L step.J (histScale step.L p) i*S.rem (histScale step.L p) i+
      ∑l∈Finset.univ.erase (histPrincipalAlias step.L step.hL),
        let k:=histAliasMomentum step.L p l
        histFilter step.L step.J k i*histFilterStar step.L step.J k i*S.Gmer k i)/
      (step.L:ℂ)^4+(step.κ:ℂ)⁻¹

def actualDiagonalHistory (steps:List ActualOrdinaryHistoryStep):ActualDiagonalPoleSplit:=
  steps.foldl actualOrdinaryPoleStep actualHardTwoPoleSplit

/-- Regular denominator from actual (8.11), after separating the
principal covariance pole. No 0/0 at harmonic momentum. -/
def actualRegularHscalar (S:ActualDiagonalPoleSplit)(p:HistMomentum):ℂ:=
  1/(S.b p*S.b (-p))-
    ∑i:Fin 4,histQ p i*histQstar p i*S.rem p i/(S.a p i*S.Ghat p i)

def actualRegularHentry (S:ActualDiagonalPoleSplit)(p:HistMomentum)(I:HistFace 2):ℂ:=
  1/(actualRegularHscalar S p*∏i∈I.val,S.Ghat p i)

def actualRegularHsymbol (S:ActualDiagonalPoleSplit)(p:HistMomentum):
    Matrix (HistFace 2) (HistFace 2) ℂ:=
  Matrix.diagonal (actualRegularHentry S p)

theorem histLine_zero (L:ℕ)(i:Fin 4):histLine L 0 i=(L:ℂ):=by
  simp [histLine]

theorem histBox_zero (L:ℕ)(hL:0<L):histBox L 0=1:=by
  have hLc:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
  simp [histBox,hLc]

theorem histAliasPrincipalMomentum (L:ℕ)(hL:0<L)(p:HistMomentum):
    histAliasMomentum L p (histPrincipalAlias L hL)=histScale L p:=by
  funext i
  simp [histAliasMomentum,histPrincipalAlias,histScale]

structure PoleNormalizedAtZero (S:ActualDiagonalPoleSplit):Prop where
  hs:S.s 0=0
  hb:S.b 0=1
  ha:∀i,S.a 0 i=1

theorem actualHardPoleNormalized: PoleNormalizedAtZero actualHardTwoPoleSplit:=by
  constructor
  · simp [actualHardTwoPoleSplit,histScale,histDelta,histQ,histQstar]
  · rfl
  · intro i
    norm_num [actualHardTwoPoleSplit,histScale,histLine]

theorem actualOrdinaryPoleNormalized (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (h: PoleNormalizedAtZero S):PoleNormalizedAtZero (actualOrdinaryPoleStep S step):=by
  have hLc:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  have hscale:histScale step.L 0=0:=by funext i; simp [histScale]
  constructor
  · simp [actualOrdinaryPoleStep,hscale,h.hs]
  · simp [actualOrdinaryPoleStep,hscale,h.hb,histBox_zero step.L step.hL]
  · intro i
    simp [actualOrdinaryPoleStep,hscale,h.ha i,histFilter,histFilterStar,
      histBox_zero step.L step.hL,histLine_zero] <;>
      field_simp [hLc] <;> ring

theorem actualOrdinaryFoldNormalized (steps:List ActualOrdinaryHistoryStep)
    (S:ActualDiagonalPoleSplit)(h:PoleNormalizedAtZero S):
    PoleNormalizedAtZero (steps.foldl actualOrdinaryPoleStep S):=by
  induction steps generalizing S with
  | nil=>exact h
  | cons step steps ih=>
    exact ih (actualOrdinaryPoleStep S step) (actualOrdinaryPoleNormalized S step h)

theorem actualDiagonalHistoryNormalized (steps:List ActualOrdinaryHistoryStep):
    PoleNormalizedAtZero (actualDiagonalHistory steps):=
  actualOrdinaryFoldNormalized steps actualHardTwoPoleSplit actualHardPoleNormalized

theorem actualRegularHAtZero (S:ActualDiagonalPoleSplit)(h:PoleNormalizedAtZero S):
    actualRegularHsymbol S 0=1:=by
  have hg:∀i,S.Ghat 0 i=1:=by intro i; simp [ActualDiagonalPoleSplit.Ghat,h.hs,h.ha i]
  have hh:actualRegularHscalar S 0=1:=by
    simp [actualRegularHscalar,h.hb,histQ,histQstar,h.ha,hg]
  have he:∀I:HistFace 2,actualRegularHentry S 0 I=1:=by
    intro I
    simp [actualRegularHentry,hh,hg]
  ext I J
  by_cases hij:I=J <;> simp [actualRegularHsymbol,Matrix.diagonal_apply,Matrix.one_apply,hij,he]

/-- Exact meromorphic ordinary covariance recursion on the principal
nonpole domain, using the SAME nonprincipal aliases as in the split.
No assertion that Gmer is a regular harmonic evaluation. -/
theorem actualOrdinaryGmerRecursion (S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(i:Fin 4)(hs:S.s (histScale step.L p)≠0)(hκ:step.κ≠0):
    (actualOrdinaryPoleStep S step).Gmer p i=
      (∑l:HistAlias step.L,
        let k:=histAliasMomentum step.L p l
        histFilter step.L step.J k i*histFilterStar step.L step.J k i*S.Gmer k i)/
        (step.L:ℂ)^4+(step.κ:ℂ)⁻¹:=by
  classical
  have hLc:(step.L:ℂ)≠0:=by exact_mod_cast step.hL.ne'
  rw [←Finset.sum_erase_add (s:=Finset.univ)
    (f:=fun l:HistAlias step.L=>let k:=histAliasMomentum step.L p l
       histFilter step.L step.J k i*histFilterStar step.L step.J k i*S.Gmer k i)
    (Finset.mem_univ (histPrincipalAlias step.L step.hL))]
  simp only [histAliasPrincipalMomentum, ActualDiagonalPoleSplit.Gmer,
    ActualDiagonalPoleSplit.Ghat,actualOrdinaryPoleStep]
  have hκc:(step.κ:ℂ)≠0:=by exact_mod_cast hκ
  field_simp [hLc,hs,hκc]
  ring

#print axioms histAliasPrincipalMomentum
#print axioms actualHardPoleNormalized
#print axioms actualOrdinaryPoleNormalized
#print axioms actualDiagonalHistoryNormalized
#print axioms actualRegularHAtZero
#print axioms actualOrdinaryGmerRecursion
end Step17Source.Occupied.HardTwo
