import HcvClaim
import OsFourClaim
import EuhClaim

/-!
# Transporting the unique Euclidean clock to a Poincaré representation
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open scoped NNReal
open OsReflection HeatCurve EuclideanEnergy
namespace CommonTime
variable {T : Theory}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : ℝ≥0 → H →L[ℂ] H} {U : E4 → H ≃ₗᵢ[ℂ] H}

def transported (P : ℝ≥0 → H →L[ℂ] H) (J : H ≃ₗᵢ[ℂ] T.H) (t : ℝ) : T.H →L[ℂ] T.H :=
  J.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((P t.toNNReal).comp J.symm.toContinuousLinearEquiv.toContinuousLinearMap)

def TransferClaim : Prop :=
  ∀ {T : Theory} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : ℝ≥0 → H →L[ℂ] H} {U : E4 → H ≃ₗᵢ[ℂ] H}, OsReflection.Translations P U →
    ∀ J : H ≃ₗᵢ[ℂ] T.H, (∀ x v, J (U x v) = T.U.trans x (J v)) →
    Continuation T (transported (T := T) P J) ∧ T.U.SpectrumIn forwardCone ∧
    ∃ B : T.U.BorelCalculus, (∀ t, 0 ≤ t →
      transported (T := T) P J t = B.read (ChiralValues.heat t)) ∧
      ∀ (t : ℝ≥0) (v : H), J (P t v) = B.read (ChiralValues.heat t) (J v)

#print axioms CommonTime.transported
#print axioms CommonTime.TransferClaim
end CommonTime
