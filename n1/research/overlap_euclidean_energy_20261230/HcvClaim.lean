import PwrClaim
import FoEClaim

/-!
# Analyticity and uniqueness of positive-time continuation from the unit step
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open scoped NNReal ComplexOrder
open OsReflection HeatPower EuclideanEnergy Complex
namespace HeatCurve
variable {T : Theory}

def AnalyticClaim : Prop :=
  ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : ℝ≥0 → H →L[ℂ] H} {U : ℝ → H ≃ₗᵢ[ℂ] H}, Heat P → TimeEvolution P U →
    ∀ w v : H, DifferentiableOn ℂ (fun z : ℂ => ⟪w,P z.im.toNNReal (U z.re v)⟫_ℂ)
      {z | 0 < z.im}

def Fits (T : Theory) (P : ℝ≥0 → T.H →L[ℂ] T.H) : Prop :=
  TimeEvolution P (fun t => T.U.trans (t • axis))

def CurveClaim : Prop :=
  ∀ {T : Theory} {P : ℝ≥0 → T.H →L[ℂ] T.H}, Heat P → Fits T P →
    Continuation T (fun t => P t.toNNReal)

#print axioms HeatCurve.AnalyticClaim
#print axioms HeatCurve.Fits
#print axioms HeatCurve.CurveClaim
end HeatCurve
