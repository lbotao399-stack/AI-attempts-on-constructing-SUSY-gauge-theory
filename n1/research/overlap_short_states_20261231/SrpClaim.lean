import MtbClaim

/-!
# The comparison error and the powers of the schedule polynomial
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace ShortSchedule

open MeanScaling
variable {x r : ℕ → ℝ} {δ : ℝ}

def loglog (x : ℝ) : ℝ := 1 + Real.log (Real.log x)

def polynomial (x : ℝ) : ℝ := Real.exp (loglog x ^ 3)

def error (x : ℝ) : ℝ := Real.exp (-(loglog x ^ 4))

structure Schedule (x r : ℕ → ℝ) : Prop where
  grows : Tendsto x atTop atTop
  pos : ∀ q, 0 < r q
  ratio : ∃ A B : ℝ, 0 < B ∧ ∀ᶠ q in atTop, Real.log (r q) = A - B * x q

def ErrorClaim : Prop :=
  ∀ {x : ℕ → ℝ}, Tendsto x atTop atTop → ∀ C : ℝ,
    Tendsto (fun q => (polynomial (x q)) ^ C * error (x q)) atTop (𝓝 0)

def SmallClaim : Prop :=
  ∀ {x r : ℕ → ℝ}, Schedule x r → Tendsto r atTop (𝓝 0) ∧
    ∀ (C : ℝ) (δ : ℝ), 0 < δ →
      Tendsto (fun q => (polynomial (x q)) ^ C * (r q) ^ δ) atTop (𝓝 0)

#print axioms ShortSchedule.loglog
#print axioms ShortSchedule.polynomial
#print axioms ShortSchedule.error
#print axioms ShortSchedule.Schedule
#print axioms ShortSchedule.ErrorClaim
#print axioms ShortSchedule.SmallClaim
end ShortSchedule
