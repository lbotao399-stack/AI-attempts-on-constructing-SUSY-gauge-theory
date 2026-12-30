import FoEClaim
import ChVSymbols

/-!
# Identify the Euclidean operators with the heat multipliers of the same translations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open ChiralValues
open EuclideanEnergy Complex
namespace EuclideanHeat
variable {T : Theory}

def Identification : Prop :=
  ∀ {T : Theory} {U : ℝ → T.H →L[ℂ] T.H}, Continuation T U →
    Nonempty T.U.BorelCalculus ∧
    ∀ B : T.U.BorelCalculus, ∀ t, 0 < t → U t = B.read (heat t)

def Formula : Prop :=
  ∀ {T : Theory} {U : ℝ → T.H →L[ℂ] T.H}, Continuation T U →
    U 0 = ContinuousLinearMap.id ℂ T.H →
    ∃ B : T.U.BorelCalculus, ∀ t, 0 ≤ t → U t = B.read (heat t)

#print axioms EuclideanHeat.Identification
#print axioms EuclideanHeat.Formula
end EuclideanHeat
