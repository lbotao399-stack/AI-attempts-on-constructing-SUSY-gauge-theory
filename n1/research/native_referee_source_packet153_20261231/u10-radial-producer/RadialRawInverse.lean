import FreeRawRotation
import JtCore

/-! Actual filtration and finite polynomial inverse of the radial raw
expansion. This isolates the native finite-count proof needed for the
global ordinary free derivative. No inverse matrix or free EOM is used. -/
noncomputable section
open scoped BigOperators
open LatticeGap
namespace LinearJets
namespace RadialRaw

/-- Words of bounded half-weight with at least k factors. -/
def countDim (n k : ℕ) : Submodule ℂ Raw :=
  Submodule.span ℂ {P | ∃ l : List Factor,
    wordWeight l ≤ n ∧ k ≤ l.length ∧ P = word l}

def expandL : Module.End ℂ Raw := expand.toLinearMap

/-- 1-E lowers to zero after finitely many applications because E−1
raises count at fixed weight. -/
def correction : Module.End ℂ Raw := 1 - expandL

/-- Explicit finite polynomial, enough on total half-weight ≤n.
For a constant the correction is zero as well. -/
def inverseAt (n : ℕ) : Module.End ℂ Raw :=
  ∑ j ∈ Finset.range (n / 3 + 1), correction ^ j

theorem inverse_right_at (n : ℕ) (P : Raw)
    (h : (correction ^ (n / 3 + 1)) P = 0) :
    inverseAt n (expandL P) = P := by
  have hE : 1 - correction = expandL := by
    unfold correction
    abel
  have he := geom_sum_mul_neg correction (n / 3 + 1)
  rw [hE] at he
  have t := DFunLike.congr_fun he P
  simpa [inverseAt,LinearMap.mul_apply,h] using t

theorem inverse_left_at (n : ℕ) (P : Raw)
    (h : (correction ^ (n / 3 + 1)) P = 0) :
    expandL (inverseAt n P) = P := by
  have hE : -(correction - 1) = expandL := by
    unfold correction
    abel
  have he := mul_geom_sum correction (n / 3 + 1)
  have he' := congrArg Neg.neg he
  rw [← neg_mul,hE,neg_sub] at he'
  have t := DFunLike.congr_fun he' P
  simpa [inverseAt,LinearMap.mul_apply,h] using t

/-- Derivative of an ordinary linear factor. -/
def derivativeFactor (μ : Fin 4) : Factor → Factor
  | (.curv ds ρ σ,a) => (.curv (μ::ds) ρ σ,a)
  | (.gluino ds α,a) => (.gluino (μ::ds) α,a)

/-- Ordinary derivation, retaining every factor position and order.
The later quotient by the ordinary linear jet ideal supplies the
commutation of repeated smooth partial derivatives. -/
def derivativeWord (μ : Fin 4) (l : List Factor) : Raw :=
  ∑ i : Fin l.length,
    word (l.take i.val ++ [derivativeFactor μ (l.get i)] ++ l.drop (i.val+1))

def derivativeRaw (μ : Fin 4) : Module.End ℂ Raw :=
  (Finsupp.linearCombination ℂ (fun w : FreeMonoid Factor =>
    derivativeWord μ w.toList)).comp
    FreeAlgebra.equivMonoidAlgebraFreeMonoid.toLinearMap

/-- Actual finite-weight free derivative polynomial in E, E−1 and
ordinary δ. This is valid on weight ≤n once count nilpotency is proved
on the two filtrations n and n+2. -/
def freeDerivativeAt (n : ℕ) (μ : Fin 4) : Module.End ℂ Raw :=
  (inverseAt (n+2)).comp ((derivativeRaw μ).comp expandL)

/-- Exact ordinary evaluation ideal: NO linear field equation or radial
gauge condition. Translation preserves this definition. -/
def ordinaryZero : Submodule ℂ Raw :=
  ⨅ Φ : Smooth, LinearMap.ker (LinearJets.linValue Φ).toLinearMap

#print axioms LinearJets.RadialRaw.countDim
#print axioms LinearJets.RadialRaw.inverse_right_at
#print axioms LinearJets.RadialRaw.inverse_left_at
#print axioms LinearJets.RadialRaw.derivativeRaw
#print axioms LinearJets.RadialRaw.freeDerivativeAt
#print axioms LinearJets.RadialRaw.ordinaryZero
end RadialRaw
end LinearJets
