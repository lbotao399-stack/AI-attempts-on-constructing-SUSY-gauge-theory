import ActualOriginalCurrentFluxSpinMatrices
import XuGap.WardAxes
import XuGap.WardUndivided

/-! Literal OLD original all-four-AP field equations (9),(9a)
in the actual physical source basis. The one-slot and three-slot
coefficients are FIELD-ORDER centered X coefficients. The actual
occupied field-order read must be used (not a raw Majorana word;
a triple acquires the opposite ket phase to a singleton).
Gauge-force coefficient is already multiplied by the literal
original density; there is no division by the collar at zero
and no pointwise Pfaffian division. Native source-only. -/
noncomputable section
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix
variable {n:ℕ}[NeZero n]

def originalMinusSlot (i:Slot n):Bool:=decide (2≤i.2.1.val)

def originalTripleChargeMinus (i j k:Slot n):Bool:=
  ((originalMinusSlot i)&& (originalMinusSlot j != originalMinusSlot k))

/-- Actual physical T_a=−iσ_a/2 strike is −1/2 times the
already native WardAxes colorRotation iPauli velocity. -/
def originalPhysicalStrike (f:Config n→ℂ)(e:Link n)(a:Fin 3)(U:Config n):ℂ:=
  (-1/2:ℂ)*velocity (colorRotation e a).flow f U

/-- Symmetrized forward/backward site strike, exactly original
weighted current identity (2),(4). The backward stored derivative
is rotated at the physical predecessor. Ad coefficient is held
inside this first differential, not differentiated a second time. -/
def originalSymmetricSiteStrike (f:Config n→ℂ)(U:Config n)
    (x:Site n)(ν:Fin 4)(a:Fin 3):ℂ:=
  originalPhysicalStrike f (x,ν) a U+
    ∑ b:Fin 3,(adjColor (U (retreat x ν,ν))⁻¹ a b:ℂ)*
      originalPhysicalStrike f (retreat x ν,ν) b U

def originalWeightedForce (β:ℝ)(U:Config n)(x:Site n)(ν:Fin 4)(a:Fin 3):ℂ:=
  (2/(β:ℂ))*originalSymmetricSiteStrike (gaugeFactor β) U x ν a

/-- Same SITE strike on the literal original massless overlap D.
The compiled dirac_live donor proves it is the actual derivative
on the positive original density support; no inverse D. -/
def originalSymmetricDiracStrike (U:Config n)(x:Site n)(ν:Fin 4)(a:Fin 3):Op n:=
  fun i j=>originalSymmetricSiteStrike (fun V=>overlap V i j) U x ν a

theorem originalSymmetricDiracStrike_tangent (U:Config n)
    (x:Site n)(ν:Fin 4)(a:Fin 3)(i j:Slot n):
    originalSymmetricDiracStrike U x ν a i j=
      (-1/2:ℂ)*(diracTangent (colorRotation (x,ν) a) U i j+
        ∑ b:Fin 3,(adjColor (U (retreat x ν,ν))⁻¹ a b:ℂ)*
          diracTangent (colorRotation (retreat x ν,ν) b) U i j):=by
  unfold originalSymmetricDiracStrike originalSymmetricSiteStrike
    originalPhysicalStrike diracTangent
  rw [mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem originalWeightedForce_at_zero (β:ℝ)(U:Config n)(x:Site n)
    (ν:Fin 4)(a:Fin 3)(hz:gaugeDensity β U=0):
    originalWeightedForce β U x ν a=0:=by
  simp [originalWeightedForce,originalSymmetricSiteStrike,originalPhysicalStrike,
    factor_zero _ β U hz]

/-- Equation (9) E1: EXACT 2γ(F) P+ D P− X /(h t).
Plus output is native α=0,1, and the input spin is negative.
All physical raw curvature and color factors come from same U. -/
def originalE1Row (h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2):Slot n→ℂ:=
  fun i=>if originalMinusSlot i then
    (2/((h*t:ℝ):ℂ))*
      ∑ a:Fin 3,∑ b:Fin 2,
        curvatureSpin U x a (originalPlusIndex α) (originalPlusIndex b)*
          overlap U (x,originalPlusIndex b,a) i
    else 0

/-- Weighted E2 one-field contribution, including genuine R(o)
trace subtraction (9a), with trace over ALL original slots.
Gauge factor appears exactly on R, force already undivided.
Only negative-charge input survives. -/
def originalWeightedE2Row (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2):Slot n→ℂ:=
  fun i=>if originalMinusSlot i then
    (1/((h*t:ℝ):ℂ))*
      ∑ν:Fin 4,∑a:Fin 3,∑b:Fin 2,
        let j:Slot n:=(x,originalMinusIndex b,a)
        let d:=originalSymmetricDiracStrike U x ν a
        gammaSpin ν (originalPlusIndex α) (originalMinusIndex b)*
          ((if j=i then originalWeightedForce β U x ν a else 0)+
            gaugeFactor β U*(2/(β:ℂ))*
              ((if j=i then (1/2:ℂ)*Matrix.trace d else 0)-d j i))
    else 0

/-- Weighted E2 three FIELD-ORDER X factors in their literal
positions (i,j,k). First X is the local negative spin; the
quadratic charge-neutral pair must have opposite chirality.
Do not sum over a second physical site/color for that first X.
Ordered repeated slot assignments are retained (they cancel in
the actual exterior read). -/
def originalWeightedE2Triple (β h t:ℝ)(U:Config n)(x:Site n)(α:Fin 2)
    (i j k:Slot n):ℂ:=
  if i.1=x ∧ originalTripleChargeMinus i j k then
    gaugeFactor β U*(1/(β:ℂ))*(1/((h*t:ℝ):ℂ))*
      ∑ν:Fin 4,gammaSpin ν (originalPlusIndex α) i.2.1*
        (charge*originalSymmetricDiracStrike U x ν i.2.2 : Op n) j k
  else 0

/-- On zero-weight configurations all E2 terms vanish as
UNDIVIDED coefficients; no logarithm or point Pf division. -/
theorem originalWeightedE2Row_zero (β h t:ℝ)(U:Config n)(x:Site n)
    (α:Fin 2)(i:Slot n)(hz:gaugeDensity β U=0):
    originalWeightedE2Row β h t U x α i=0:=by
  simp [originalWeightedE2Row,gaugeFactor,hz,originalWeightedForce_at_zero β U _ _ _ hz]

theorem originalWeightedE2Triple_zero (β h t:ℝ)(U:Config n)(x:Site n)
    (α:Fin 2)(i j k:Slot n)(hz:gaugeDensity β U=0):
    originalWeightedE2Triple β h t U x α i j k=0:=by
  simp [originalWeightedE2Triple,gaugeFactor,hz]

end XuGap.ActualMicroscopicRowsU01
#print axioms XuGap.ActualMicroscopicRowsU01.originalSymmetricDiracStrike_tangent
#print axioms XuGap.ActualMicroscopicRowsU01.originalWeightedE2Row_zero
