import TargetReconstruction.Auxiliary.Integrand
import TargetReconstruction.Auxiliary.Split
import Paper.Wilson

/-! Rectangular sums of whole observables for the actual normalized auxiliary measure. -/

namespace TargetBareSeeds
noncomputable section
open Matrix MeasureTheory Paper TargetReconstruction
open TargetReconstruction.Step05

variable {N : ℕ+} {c : SU2 → ℝ}
  {θ : Grassmann N → Grassmann N} {a b : ℕ}

abbrev Obs (N : ℕ+) := GaugeField (N * 2) → Grassmann N

def bracket (β : ℝ) (c : SU2 → ℝ) (u m : ℝ)
    (θ : Grassmann N → Grassmann N) (X Y : Obs N) : ℂ :=
  auxExpectation β c u m fun U => θ (X (mirrorLinks U)) * Y U

def filled (β : ℝ) (c : SU2 → ℝ) (u m : ℝ)
    (θ : Grassmann N → Grassmann N) (X Y : Obs N) (U : GaugeField (N * 2)) : ℂ :=
  (wilsonWeight β c U : ℂ) * integrand u m (fun V => θ (X (mirrorLinks V)) * Y V) U

theorem filled_integrable (β u m : ℝ) (hc : IsCutoff c) (hθ : IsMirror θ)
    {X Y : Obs N} (hX : InPast X) (hY : InPast Y) :
    Integrable (filled β c u m θ X Y) (gaugeMeasure (N * 2)) := by
  obtain ⟨h, C, hC⟩ := tameIntegrand N u m θ hθ X Y hX hY
  have w : Continuous (fun U : GaugeField (N * 2) => (wilsonWeight β c U : ℂ)) :=
    Complex.continuous_ofReal.comp (wilsonFamily N β hc).continuous
  exact (Integrable.of_bound (μ := gaugeMeasure (N * 2)) h.aestronglyMeasurable C
    (ae_of_all _ hC)).bdd_mul w.measurable.aestronglyMeasurable
      (ae_of_all _ (continuous_bounded w).choose_spec)

theorem bracket_eq (β u m : ℝ) (c : SU2 → ℝ) (θ : Grassmann N → Grassmann N)
    (X Y : Obs N) :
    bracket β c u m θ X Y =
      (∫ U, filled β c u m θ X Y U ∂gaugeMeasure (N * 2)) /
        auxIntegral (N := N) β c u m (fun _ => 1) := by
  unfold bracket auxExpectation
  apply congrArg (· / auxIntegral (N := N) β c u m (fun _ => 1))
  exact integral_congr_ae (.of_forall fun U => by
    simp only [filled,integrand,Complex.ofReal_mul,mul_assoc])

theorem bracket_rectangle (β u m : ℝ) (hc : IsCutoff c) (hθ : IsMirror θ)
    {X : Fin a → Obs N} {Y : Fin b → Obs N}
    (hX : ∀ i, InPast (X i)) (hY : ∀ j, InPast (Y j)) :
    bracket β c u m θ (fun U => ∑ i, X i U) (fun U => ∑ j, Y j U) =
      ∑ i, ∑ j, bracket β c u m θ (X i) (Y j) := by
  have eq : filled β c u m θ (fun U => ∑ i, X i U) (fun U => ∑ j, Y j U) =
      fun U => ∑ i, ∑ j, filled β c u m θ (X i) (Y j) U := by
    funext U
    simp only [filled, integrand, mirror_sum hθ, Finset.sum_mul_sum]
    simp only [Finset.mul_sum, map_sum]
  have H := fun i j => filled_integrable β u m hc hθ (hX i) (hY j)
  simp only [bracket_eq,eq,← Finset.sum_div]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => H i j)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => H i j

end
end TargetBareSeeds

#print axioms TargetBareSeeds.Obs
#print axioms TargetBareSeeds.bracket
#print axioms TargetBareSeeds.filled
#print axioms TargetBareSeeds.filled_integrable
#print axioms TargetBareSeeds.bracket_eq
#print axioms TargetBareSeeds.bracket_rectangle
