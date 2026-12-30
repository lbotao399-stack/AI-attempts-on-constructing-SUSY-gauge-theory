import LapClaim

/-!
# Polarization on the grid and the half-step factorization
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric
namespace LocalHankel
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {ι : Type}

def draw (f : ι → H) : (ι →₀ ℂ) →ₗ[ℂ] H := Finsupp.linearCombination ℂ f

theorem sample (f : ι → H) (i : ι) : draw f (Finsupp.single i 1) = f i := by
  simp [draw]

theorem lift (f g u v : ι → H)
    (h : ∀ i j, ⟪f i,g j⟫_ℂ = ⟪u i,v j⟫_ℂ) (x y : ι →₀ ℂ) :
    ⟪draw f x,draw g y⟫_ℂ = ⟪draw u x,draw v y⟫_ℂ := by
  simp only [draw, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right,h]

theorem finite_range [Finite ι] (f : ι → H) :
    FiniteDimensional ℂ (LinearMap.range (draw f)) := by
  unfold draw
  rw [Finsupp.range_linearCombination]
  exact FiniteDimensional.span_of_finite ℂ (Set.finite_range f)

#print axioms LocalHankel.draw
#print axioms LocalHankel.sample
#print axioms LocalHankel.lift
#print axioms LocalHankel.finite_range
end LocalHankel
