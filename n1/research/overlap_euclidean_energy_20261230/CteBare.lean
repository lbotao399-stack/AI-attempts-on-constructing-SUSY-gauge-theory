import CteData
import HcvEnd
import FoEEnd

/-!
# The forward spectrum does not require any field data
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

/-- Supply an inhabitant only to instantiate the field-independent spectrum lemma.
The statement and its output contain no choices of fields, labels or charges. -/
theorem spectrum (u : OsReflection.Translations P U) (a : Cover U) :
    (representation u a).SpectrumIn forwardCone := by
  let V := representation u a
  let d : Data V := {
    L := ℂ, dim := 0, field := 0, der := 0, star := 0, rot := 1,
    δ := 0, δb := 0, Q := 0, Qb := 0, a := 0, r := 0, rb := 0, φ := 0, φb := 0,
    R := 0, J := 0, Jb := 0, Θ := 0 }
  exact (EuclideanEnergy.spectrum
    (HeatCurve.continuation (T := theory (0 : V.smooth) d) u.heat u.realTime)).2

#print axioms CommonTime.spectrum
end CommonTime
