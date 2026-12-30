import Recovered.Transfer

/-! Sufficient one-sided comparisons in Haar mean. The original columns are never divided pointwise. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open MeasureTheory Filter Topology
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {P : Set X} {F : ℕ → X → ℝ} {Y : ∀ x ∈ P, ℕ → ℝ}
variable {b m r δ : ℝ}
variable {f : X → ℝ}

omit [IsFiniteMeasure μ] in
def excess_test (hf : Integrable f μ) (h : ∀ x, 0 ≤ f x)
    (g : ∀ j, IntegrableOn (F j) P μ) (p : ∀ j x, 0 ≤ F j x)
    (budget : ∀ ε : ℝ, 0 < ε → ∃ᶠ j in atTop, (∫ x in P, F j x ∂μ) ≤ δ+ε)
    (e : ∀ᵐ x ∂μ.restrict P, ∀ q : x ∈ P, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ j in atTop, Y x q j ≤ (f x + F j x) + ε) :
    Test μ P Y ((∫ x, f x ∂μ)+δ) where
  readings j x := f x + F j x
  integrable j := hf.integrableOn.add (g j)
  above := e
  budget := by
    intro ε he
    refine ⟨0,le_rfl,(budget ε he).mono ?_⟩
    intro j t
    have l (x) : max (-0:ℝ) (f x + F j x) = f x + F j x := by
      rw [neg_zero,max_eq_right (add_nonneg (h x) (p j x))]
    simp only [l]
    rw [integral_add hf.integrableOn (g j),add_assoc]
    exact add_le_add (setIntegral_le_integral hf (Eventually.of_forall h)) t

omit [IsFiniteMeasure μ] in
def exact_test (hf : Integrable f μ) (h : ∀ x, 0 ≤ f x)
    (e : ∀ᵐ x ∂μ.restrict P, ∀ q : x ∈ P, Tendsto (Y x q) atTop (𝓝 (f x))) :
    Test μ P Y (∫ x, f x ∂μ) where
  readings _ := f
  integrable _ := hf.integrableOn
  above := by
    filter_upwards [e] with x v
    intro q ε he
    exact ((v q).eventually (eventually_lt_nhds
      (show f x < f x + ε by linarith only [he]))).mono (fun _ z => le_of_lt z)
  budget := by
    intro ε he
    refine ⟨0,le_rfl,(Eventually.of_forall (fun _ => ?_)).frequently⟩
    simp only [neg_zero,max_eq_right (h _)]
    exact (setIntegral_le_integral hf (Eventually.of_forall h)).trans (le_add_of_nonneg_right he.le)

#print axioms XuGap.MagneticGrid.Recovered.excess_test
#print axioms XuGap.MagneticGrid.Recovered.exact_test

end XuGap.MagneticGrid.Recovered
end
