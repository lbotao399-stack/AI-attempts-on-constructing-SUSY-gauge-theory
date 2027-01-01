import Step05ActualFirstMeasuredHeldPhysicalChart432
import B7ActualOldOneUsedMixedHeldKernelScore432
import ActualOldNumericalAxialArgumentMeasurable432
import B7ActualOldOneUsedOptionalHaar432
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! Direct ACTUAL FIRST compound mixed held normalized physical score (12.6).
One actual principal used covariance and SAME complete raw held
links, freeze hard U while V moves, same actual mean, Haar Jacobian
and Q=y^-1 C^-1. Normalized log-difference avoids Pfaffian division.
Full fixed protected good extension/derivative/domain receipts
separate; no differentiation of Borel masks. Source only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
variable {N:ℕ+}{I RR X:Type}[Fintype I][DecidableEq I][Fintype RR]
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (A:ActualFirstHeldPhysicalCoordinates N I RR)
local notation "Used"=>A.used
variable (B:X→ActualFirstHeldPhysicalCoordinates N I RR)

/-- The literal full selected regular physical held link
roster. All physical colors of every held link occur in Used;
true complete raw/hard test support separately registered.
No partial-link Haar substitution, no frozen/tree draws. -/
structure ActualFirstMixedHeldLinkReceipt432 where
  held:Finset (Link (N*2).val)
  active:∀e∈held,∀c:Fin 3,∃i:I,A.w.loc i=(e,c)∧i∈Used
  notFrozen:∀e∈held,A.frozen e=false
  usedEq:∀x,(B x).used=Used
  locEq:∀x,(B x).w.loc=A.w.loc
  patchEq:∀x,(B x).w.patch=A.w.patch
  activeEq:∀x,(B x).w.active=A.w.active
  frozenEq:∀x,(B x).frozen=A.frozen
  UFEq:∀x,(B x).UF=A.UF
  unusedEq:∀x,(B x).unused=A.unused
  cutEq:∀x,(B x).cut=A.cut
  yEq:∀x,(B x).y=A.y

variable (R:ActualFirstMixedHeldLinkReceipt432 A B)

def actualFirstMixedHeldLog432(z:Used→ℝ)(x:X)(e:Link (N*2).val)(c:Fin 3):ℝ:=
  actualOldSmallLog432 (A.rawNative z e*((B x).Ubar e)⁻¹) c

def actualFirstMixedHeldZ432(z:Used→ℝ)(x:X)(i:Used):ℝ:=
  let e:=(A.w.loc i.val).1
  let c:=(A.w.loc i.val).2
  if e∈R.held then Real.sqrt A.y*
      (actualFirstMixedHeldLog432 A B z x e c-(B x).w.mean (B x).rows i.val)
  else z i

def actualFirstMixedHeldCov432(x:X):Matrix Used Used ℝ:=
  ((B x).w.cov (B x).rows).submatrix Subtype.val Subtype.val

def actualFirstMixedHeldPrecision432(x:X):Matrix Used Used ℝ:=
  A.y⁻¹ • (actualFirstMixedHeldCov432 A B x)⁻¹

def actualFirstMixedHeldRadius432(z:Used→ℝ)(x:X)(e:Link (N*2).val):ℝ:=
  Real.sqrt (∑c:Fin 3,(actualFirstMixedHeldLog432 A B z x e c)^2)

/-- Exact log of mixed density up to ONE parameter-independent
normalization. Original Gaussian principal marginal, held Haar
jacobian per physical link once. Requires true positive
covariance and strict injective Haar chart. -/
def actualFirstMixedHeldKernelLog432(β:ℂ)(z:Used→ℝ)(x:X):ℂ:=
  let C:=actualFirstMixedHeldCov432 A B x
  let Q:=actualFirstMixedHeldPrecision432 A B x
  let v:=actualFirstMixedHeldZ432 A B R z x
  -(1/2:ℂ)*(Real.log C.det:ℂ) -
    β/2*(∑ i:Used,∑j:Used,(v i*Q i j*v j:ℝ):ℂ) -
    (∑ e∈R.held,
      (Real.log (actualOldOwnerHaarSincRatio432 (actualFirstMixedHeldRadius432 A B z x e)):ℂ))

/-- Actual normalized density ratio at the fixed evaluation
point, including complex beta, no division by physical Z. -/
def actualFirstMixedHeldKernelRatio432(β:ℂ)(z:Used→ℝ)(x0 x:X):ℂ:=
  Complex.exp (actualFirstMixedHeldKernelLog432 A B R β z x-
    actualFirstMixedHeldKernelLog432 A B R β z x0)

theorem actualFirstMixedHeldKernelRatioSelf432(β:ℂ)(z:Used→ℝ)(x:X):
    actualFirstMixedHeldKernelRatio432 A B R β z x x=1:=by
  simp [actualFirstMixedHeldKernelRatio432]

variable {k:ℕ}
variable (F:(Fin k→ℝ)→ActualFirstHeldPhysicalCoordinates N I RR)
variable (RF:ActualFirstMixedHeldLinkReceipt432 A F)
-- Actual physical curve F must additionally have F 0 = A and the exact
-- registered same first copied measured table at every parameter; the
-- following ratio/score formulas themselves are total definitions.

def actualFirstMixedHeldKernelScore432(β:ℂ)(order:List (Fin k))(z:Used→ℝ):ℂ:=
  actualOldOrderedParamDerivative432 order
    (actualFirstMixedHeldKernelRatio432 A F RF β z 0) 0

theorem actualFirstMixedHeldKernelScoreZero432(β:ℂ)(z:Used→ℝ):
    actualFirstMixedHeldKernelScore432 A F RF β [] z=1:=by
  exact actualFirstMixedHeldKernelRatioSelf432 A F RF β z 0

end Step17Source.Occupied.Marked
