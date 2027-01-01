import ActualFiniteRegulatorNormalizedTransfer432
import XuGap.ActualFiniteSU2OverlapU01
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
open MeasureTheory Finset Set
open scoped BigOperators
noncomputable section
namespace XuGap
open ActualFiniteSU2OverlapU01
open ActualFiniteRegulatorProduct
variable {n : ℕ} [NeZero n]
abbrev CollarLabel (n : ℕ) := Site n × Fin 4 × Fin 4

def fixedCollarWeight (β : ℝ) (p : CollarLabel n) (U : Config n) : ℂ :=
  if p.2.1 < p.2.2 then (plaquetteWeight β (plaquette U p.1 p.2.1 p.2.2) : ℂ) else 1

def runningCollarWeight (β : ℝ) (ρ : Mat2 → ℝ) (p : CollarLabel n) (U : Config n) : ℂ :=
  if p.2.1 < p.2.2 then
    (Real.exp ((β/2)*traceReal (plaquette U p.1 p.2.1 p.2.2)) * ρ (plaquette U p.1 p.2.1 p.2.2) : ℝ)
  else 1

def collarDifference (β : ℝ) (ρ : Mat2 → ℝ) (p : CollarLabel n) (U : Config n) : ℂ :=
  runningCollarWeight β ρ p U - fixedCollarWeight β p U

def actualCollarSource (m : ℝ) (k : ℕ) (f : Config n → Fin k → Slot n → ℂ) : Config n → ℂ :=
  fun U => fieldWord U m k (f U)

def actualCollarVacuum (m : ℝ) : Config n → ℂ := fun U => vacuum U m

theorem fixedWeight_prod (β : ℝ) (U : Config n) :
    (∏ p : CollarLabel n, fixedCollarWeight β p U) = (gaugeDensity β U : ℂ) := by
  unfold fixedCollarWeight gaugeDensity
  simp only [Fintype.prod_prod_type, Complex.ofReal_prod]
  congr 1

-- The comparison uses the same ordered Berezin words and vacuum, including
-- zero-Pfaffian configurations. It is not a density ratio of measures.
def actualU01CollarPath (β m : ℝ) (ρ : Mat2 → ℝ) (k : ℕ) (f : Config n → Fin k → Slot n → ℂ) (z : ℂ) : ℂ :=
  normalized (linkMeasure n) (univ : Finset (CollarLabel n)) (fixedCollarWeight β)
    (collarDifference β ρ) (actualCollarSource m k f) (actualCollarVacuum m) z

theorem actualU01CollarPath_zero (β m : ℝ) (ρ : Mat2 → ℝ) (k : ℕ) (f : Config n → Fin k → Slot n → ℂ) :
    actualU01CollarPath β m ρ k f 0 = expectation β m k f := by
  unfold actualU01CollarPath normalized N value actualCollarSource actualCollarVacuum expectation numerator denominator
  simp only [zero_mul, add_zero, fixedWeight_prod, mul_comm]

theorem actualU01CollarPath_one (β m : ℝ) (ρ : Mat2 → ℝ) (k : ℕ) (f : Config n → Fin k → Slot n → ℂ) :
    actualU01CollarPath β m ρ k f 1 =
      (∫ U, fieldWord U m k (f U) * ∏ p : CollarLabel n, runningCollarWeight β ρ p U ∂linkMeasure n) /
      (∫ U, vacuum U m * ∏ p : CollarLabel n, runningCollarWeight β ρ p U ∂linkMeasure n) := by
  unfold actualU01CollarPath normalized N value actualCollarSource actualCollarVacuum collarDifference
  simp

theorem actualU01FixedCollarTransfer (β m : ℝ) (ρ : Mat2 → ℝ) (k : ℕ)
    (f : Config n → Fin k → Slot n → ℂ)
    (hF : ∀ T ∈ (univ : Finset (CollarLabel n)).powerset,
      Integrable (coeff univ (fixedCollarWeight β) (collarDifference β ρ) (actualCollarSource m k f) T) (linkMeasure n))
    (hV : ∀ T ∈ (univ : Finset (CollarLabel n)).powerset,
      Integrable (coeff univ (fixedCollarWeight β) (collarDifference β ρ) (actualCollarVacuum (n:=n) m) T) (linkMeasure n))
    (hD : ∀ z : ℝ, z ∈ Icc (0:ℝ) 1 → N (linkMeasure n) univ (fixedCollarWeight β) (collarDifference β ρ) (actualCollarVacuum (n:=n) m) (z:ℂ) ≠ 0) :
    actualU01CollarPath β m ρ k f 1 - expectation β m k f =
      ∫ z in (0:ℝ)..1, connected (linkMeasure n) (univ : Finset (CollarLabel n)) (fixedCollarWeight β)
        (collarDifference β ρ) (actualCollarSource m k f) (actualCollarVacuum m) (z:ℂ) := by
  rw [← actualU01CollarPath_zero β m ρ k f]
  exact normalized_transfer (linkMeasure n) univ (fixedCollarWeight β) (collarDifference β ρ) _ _ hF hV hD

#print axioms fixedWeight_prod
#print axioms actualU01CollarPath_zero
#print axioms actualU01CollarPath_one
#print axioms actualU01FixedCollarTransfer
end XuGap
