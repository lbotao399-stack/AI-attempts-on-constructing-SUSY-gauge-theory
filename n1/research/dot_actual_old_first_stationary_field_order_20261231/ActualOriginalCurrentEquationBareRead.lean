import ActualOriginalCurrentEquationRows
import XuGap.WardCenteredLink
import XuGap.CenteredFields

/-! Literal original centered field-order E1/E2 source before
chronological marked expansion. Use the native centeredField (not centeredSea, which is SOURCE
order). Exact CenteredFields.centered_field_order has factor (−i)^k
on a blade. Here raw Bra products are literal FIELD order.
These are ordered polynomial insertions, not pointwise inverse,
raw λ words or a new independently normalized expectation.
The E2 coefficient already contains the original gauge density.
The complete marked Local producer/guard and separated bound
remain named, not inferred from this exact finite operator. -/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open XuGap.OriginalMeasure.Occupied
open MeasureTheory
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

def originalE1Bra (h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2):Bra (Slot n):=
  gen (originalE1Row h t U x α)

def originalWeightedE2Bra (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2):
    Bra (Slot n):=
  gen (originalWeightedE2Row β h t U x α)+
    ∑ i:Slot n,∑ j:Slot n,∑ k:Slot n,
      originalWeightedE2Triple β h t U x α i j k •
        (gen (axis i)*gen (axis j)*gen (axis k))

theorem originalWeightedE2Bra_zero (β h t:ℝ)(U:Config n)
    (x:Site n)(α:Fin 2)(hz:gaugeDensity β U=0):
    originalWeightedE2Bra β h t U x α=0:=by
  have hr:originalWeightedE2Row β h t U x α=0:=by
    funext i
    exact originalWeightedE2Row_zero β h t U x α i hz
  simp [originalWeightedE2Bra,hr,originalWeightedE2Triple_zero β h t U x α _ _ _ hz,gen]

/-- On live support one may present E2 as the literal polynomial
with ordinary (unweighted) force. This is ONLY the gauge density
division at positive weight. The complete integral below is still
undivided and has a true smooth weighted extension at zero. -/
def originalE2LiveBra (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2):Bra (Slot n):=
  (gaugeFactor β U)⁻¹ • originalWeightedE2Bra β h t U x α

theorem originalE2LiveWeighted (β h t:ℝ)(U:Config n)
    (x:Site n)(α:Fin 2):
    gaugeFactor β U • originalE2LiveBra β h t U x α=
      originalWeightedE2Bra β h t U x α:=by
  by_cases hz:gaugeDensity β U=0
  · simp [gaugeFactor,hz,originalWeightedE2Bra_zero β h t U x α hz]
  · have hg:gaugeFactor β U≠0:=by simpa [gaugeFactor] using hz
    simp [originalE2LiveBra,smul_smul,hg]

/-- Actual undivided weighted field-order value of E1 before
a complete retained follower W. The follower is the original
same-field polynomial at this configuration. -/
def originalE1Read (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2)
    (W:Bra (Slot n)):ℂ:=
  gaugeFactor β U*centeredField U (originalE1Bra h t U x α*W)

/-- Actual E2 weighted source, no second multiplication by
gaugeFactor and no division on zero-weight points. The native
field-order centeredField includes the exact contact cancellation;
source-order centeredSea would require the full blade phase. -/
def originalE2Read (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2)
    (W:Bra (Slot n)):ℂ:=
  centeredField U (originalWeightedE2Bra β h t U x α*W)

theorem originalE2Read_same_centered (β h t:ℝ)(U:Config n)
    (x:Site n)(α:Fin 2)(W:Bra (Slot n)):
    originalE2Read β h t U x α W=
      gaugeFactor β U*centeredField U (originalE2LiveBra β h t U x α*W):=by
  unfold originalE2Read
  rw [←smul_eq_mul,←map_smul,smul_mul_assoc,originalE2LiveWeighted]

/-- Exact original physical integral with the follower and source
profile at the same sites; same bare m=0 denominator for both
equations. No division by an auxiliary fitted denominator. -/
def originalCurrentEquationNumerator (which:Bool)(β h t:ℝ)
    (f:Site n→ℂ)(α:Fin 2)(W:Config n→Bra (Slot n)):ℂ:=
  ∫U:Config n,(∑x:Site n,f x*
    if which then originalE1Read β h t U x α (W U)
    else originalE2Read β h t U x α (W U)) ∂linkMeasure n

def originalCurrentEquationExpectation (which:Bool)(β h t:ℝ)
    (f:Site n→ℂ)(α:Fin 2)(W:Config n→Bra (Slot n)):ℂ:=
  originalCurrentEquationNumerator which β h t f α W/
    denominator (n:=n) β masslessTuning

end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.originalE2Read_same_centered
