import SelectedSector.CutFunctional
import SelectedSector.GradedBoundary

/-! Vacuum energy (5) for one axis, with a pointwise factorization
only on individual half-operators. Exponentiate in the full algebra. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {A B : Type*} [Ring A] [Algebra ℝ A] [NormedRing B] [Algebra ℂ B]
    [NormedAlgebra ℝ B] [CompleteSpace B]
open LatticeGap ActualFiniteSU2OverlapU01
variable {ι γ : Type} [Fintype ι] [Fintype γ] {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {β u : ℝ} {D : Y → ι → SU2}

theorem GradedPlane.integral_bound (P : GradedPlane A B)
    (hb : 0 ≤ β) (hu : 0 ≤ u) (ha : Measurable D)
    (j : Fin 4) (exit : ι → Bool) (i : γ → Option (Fin 3))
    {x : γ → A} (hx : ∀ k, x k ∈ P.degree true) {a : A} (he : a ∈ P.degree false)
    (read : B →L[ℝ] C(Y × Y, ℂ))
    (split : ∀ p, ∀ y ∈ P.degree p, ∃ h : Y → ℂ, Integrable h μ ∧
      ∀ v w, read (P.square p y) (v,w) = conj (h v) * h w) :
    ‖cutFunctional μ β ha (turn_measurable ha (boundaryRotation j exit))
      (read (NormedSpace.exp ℝ (u • (P.left a + P.right a + (P.boundary j i x).2))))‖ ≤
      (cutFunctional μ β ha ha
        (read (NormedSpace.exp ℝ (u • (P.left a + P.right a + (P.boundary j i x).1))))).re := by
  let g := boundaryRotation j exit
  refine P.evolution j i hx he hu ((cutFunctional μ β ha ha).comp read)
    ((cutFunctional μ β ha (turn_measurable ha g)).comp read) ?_
  intro p y hy
  obtain ⟨h,hi,hf⟩ := split _ y hy
  exact cut_factor_bound μ β hb ha g hi hf

#print axioms XuGap.SelectedSector.GradedPlane.integral_bound
end XuGap.SelectedSector
