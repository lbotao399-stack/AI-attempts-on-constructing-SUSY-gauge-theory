import B7ActualOldNativeEllNumericalReadAgreement432
import Step05ActualFirstRawTaggedAllPhysicalIdentity432
import Step05ActualFirstHeldRegularPhysicalRoster432
import Step05ActualHeldBroadChartOptionalScalarReentry432
import ActualFirstSignedPhysicalStoredRead432

/-! Actual first full-minus-cut physical base-tail producer. Exact
registered hard-fine/outgoing symbols and original signed raw field.
One actual hard protector INSIDE the negative-log exponent on every
possible regular hard raw operand including negative selector tests.
A protected plateau-only evaluator cannot replace this after broad
chart defaults are expanded. Source candidate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualPhysicalRowPriceBinding851
  XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (cutF:Paper.Lattice(N*2))(cutN:Paper.Lattice N)(cutOut:Paper.Lattice M)
variable (hard:ActualHardRowConstants)(soft:ActualFirstSoftConstants)(step:ActualOrdinaryHistoryStep)
variable (v:ActualPhysicalRowScalars)(R:ℕ)

abbrev ActualFirstRawEllTailColumns432 :=
  {q:ActualOldNativeEllColumn432×ActualOldNativeEllColumn432//
    actualOldNativeEllTail432 R q.1 q.2}
abbrev ActualFirstOutEllTailColumns432 :=
  {q:ActualOldNativeEllColumn432×ActualOldNativeEllColumn432//
    actualOldNativeEllTail432 (R/(2*step.L)) q.1 q.2}

def actualFirstRawEllSignedStored432(h:ActualFirstSignedChannel432)(e:Link(N*2).val):Link(N*2).val:=
  let q:=actualFirstSignedFineStoredAt432 N h (cutN+1)
    (siteEquiv (N*2) cutF e.1,e.2)
  ((siteEquiv (N*2) cutF).symm q.1,q.2)

def actualFirstRawEllHardRead432(h:ActualFirstSignedChannel432)(p:RegisteredFace(N*2).val)
    (q:ActualFirstRawEllTailColumns432 R):Finset(Link(N*2).val):=
  (actualOldNativeEllPairRead432 v.t v.rsel p q.val.1 q.val.2).image
    (actualFirstRawEllSignedStored432 N cutF cutN h)

variable {I Rw:Type}[Fintype I][DecidableEq I][Fintype Rw]
variable (A:ActualFirstHeldPhysicalCoordinates N I Rw)

def actualFirstRawEllRegularHardRead432(h:ActualFirstSignedChannel432)
    (p:RegisteredFace(N*2).val)(q:ActualFirstRawEllTailColumns432 R):Finset(Link(N*2).val):=
  actualFirstRawEllHardRead432 N cutF cutN v R h p q∩
    actualFirstHeldRegularPhysicalRoster432 A

variable (χhard:Link(N*2).val→(Fin 3→ℝ)→ℝ)
def actualFirstRawEllProtector432(z:A.used→ℝ)(h:ActualFirstSignedChannel432)
    (p:RegisteredFace(N*2).val)(q:ActualFirstRawEllTailColumns432 R):ℝ:=
  ∏ e∈actualFirstRawEllRegularHardRead432 N cutF cutN v R A h p q,
    actualHeldBroadChartValue432 A.w A.rows (Real.sqrt A.y)⁻¹ χhard
      (actualHeldCompletion A.used z A.unused) e

/-- Sign is negative for the raw-fine tail in the integrand exponent.
Weight 1/384 once. The fine symbol is definitionally that of the
literal registered first raw fine ell, not the induced MID symbol. -/
def actualFirstRawEllProtectedExponent432(β:ℂ)(z:A.used→ℝ)(h:ActualFirstSignedChannel432)
    (p:RegisteredFace(N*2).val)(q:ActualFirstRawEllTailColumns432 R):ℂ:=
  let P:=actualFirstRawEllProtector432 N cutF cutN v R A χhard z h p q
  if P=0 then 0 else
    -β*(1/384:ℂ)*(P:ℂ)*
      (actualOldNativeEllPair432 (restrictActualRealMomentum (actualHardFineEllPhysical hard))
        (actualFirstRawSignedNativeField432 N cutF (cutN+1) h (A.rawNative z))
        v.t v.rsel p q.val.1 q.val.2:ℂ)

def actualFirstRawEllProtectedMayer432(β:ℂ)(z:A.used→ℝ)(h:ActualFirstSignedChannel432)
    (p:RegisteredFace(N*2).val)(q:ActualFirstRawEllTailColumns432 R):ℂ:=
  Complex.exp (actualFirstRawEllProtectedExponent432 N cutF cutN hard v R A χhard β z h p q)-1

theorem actualFirstRawEllProtectorZero432(β:ℂ)(z:A.used→ℝ)(h:ActualFirstSignedChannel432)
    (p:RegisteredFace(N*2).val)(q:ActualFirstRawEllTailColumns432 R)
    (e:Link(N*2).val)(he:e∈actualFirstRawEllRegularHardRead432 N cutF cutN v R A h p q)
    (hz:actualHeldBroadChartValue432 A.w A.rows (Real.sqrt A.y)⁻¹ χhard
      (actualHeldCompletion A.used z A.unused) e=0):
    actualFirstRawEllProtectedMayer432 N cutF cutN hard v R A χhard β z h p q=0:=by
  have hP:actualFirstRawEllProtector432 N cutF cutN v R A χhard z h p q=0:=by
    exact Finset.prod_eq_zero he hz
  simp [actualFirstRawEllProtectedMayer432,actualFirstRawEllProtectedExponent432,hP]

/-- Opposite sign original outgoing-only tail; no fine hard
protector and exact R/(2L) outgoing tail cutoff. Its true
output selector uses the original good V branch in an
unforced activity, including equality. -/
def actualFirstOutEllExponent432(β:ℂ)(W:Config M.val)(h:ActualFirstSignedChannel432)
    (p:RegisteredFace M.val)(q:ActualFirstOutEllTailColumns432 step R):ℂ:=
  let c:=actualFirstSoftRowConstants hard soft
  β*(1/384:ℂ)*
    (actualOldNativeEllPair432
      (restrictActualRealMomentum (actualEllSymbol (actualOrdinaryPoleStep actualHardTwoPoleSplit step)
        c.σout c.cdout c.outRoot))
      (actualOldOrdinarySignedNativeField432 M cutOut W h)
      v.tc v.rsel p q.val.1 q.val.2:ℂ)

end Step17Source.Occupied.Marked
