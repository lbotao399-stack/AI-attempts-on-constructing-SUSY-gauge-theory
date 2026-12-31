import ActualHighGenerationPower432

/-! Exact original ScheduleGeneration §8 Steps 1–4 assembly.
The tuned full coefficient is the actual source residual plus a
lower polynomial; a selected null column is a scalar lower word.
The k=1 retune of a different profile retains its lower part.
These are the actual finite source operands, not free rank alone. -/
namespace TargetReconstruction.Rotation.ActualOriginal
open Paper Complex
open scoped BigOperators
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
variable {J : Type} [Fintype J]

/-- Measured tuned coefficient and measured null directions:
the retained top column (A ei) is its literal lower word polynomial
plus its actual connected residual. For a null column the residual
is zero after the actual scalar is recorded in the lower polynomial.
This is original (25), Step 2, and (26). -/
theorem actualMeasuredColumnErrors {d : ℕ}
    (A : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
    (read : (Fin d → ℂ) →ₗ[ℂ] (J → H))
    (vec : Word V → H) (prefix suffix : J → Word V)
    (poly : Fin d → LocalWordCombination V)
    (residual : Fin d → J → H) (κ : ℝ)
    (identity : ∀ i j, read (A (Pi.single i 1)) j =
      actualLocalRead vec prefix suffix j (poly i) + residual i j)
    (normResidual : ∀ i j, ‖residual i j‖ ≤ κ) :
    ∀ i j, ‖read (A (Pi.single i 1)) j-
      actualLocalRead vec prefix suffix j (poly i)‖ ≤ κ := by
  intro i j
  rw [identity]
  simpa only [add_sub_cancel_left] using normResidual i j

/-- Actual (27): a one-input retune consists of the actual
homogeneous retained d on the common unit-integral profile, an
actual lower part (including scalar), and the true k=1 residual.
No product of independent marginals appears. The same inverse
basis solves all spectators jointly. -/
theorem actualOneInputProfileRetune {d : ℕ}
    (A : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ))
    (colError : ∀ a, ‖A a-a‖ ≤ (1/2:ℝ)*‖a‖)
    (read : (Fin d → ℂ) →ₗ[ℂ] (J → H))
    (vec : Word V → H) (prefix suffix : J → Word V)
    (allowed : Set (Word V))
    (poly : Fin d → LocalWordCombination V)
    (hpoly : ∀ i, poly i ∈ Finsupp.supported ℂ ℂ allowed)
    (residual : Fin d → J → H) (κ : ℝ) (hκ : 0≤κ)
    (identity : ∀ i j, read (A (Pi.single i 1)) j =
      actualLocalRead vec prefix suffix j (poly i)+residual i j)
    (normResidual : ∀ i j, ‖residual i j‖≤κ)
    (X err : J → H) (dret : Fin d → ℂ) (lower : LocalWordCombination V)
    (hlower : lower ∈ Finsupp.supported ℂ ℂ allowed)
    (profileIdentity : ∀ j, X j =
      read dret j+actualLocalRead vec prefix suffix j lower+err j)
    (profileResidual : ∀ j, ‖err j‖ ≤ κ) :
    ∃ B : LocalWordCombination V, B ∈ Finsupp.supported ℂ ℂ allowed ∧
      ∀ j, ‖X j-actualLocalRead vec prefix suffix j B‖ ≤
        (1+2*(d:ℝ)*‖dret‖)*κ := by
  obtain ⟨C,hC,hread⟩ := actualTunedBasisLowerRead A colError read
    vec prefix suffix allowed poly hpoly κ hκ
    (actualMeasuredColumnErrors A read vec prefix suffix poly residual κ
      identity normResidual) dret
  refine ⟨C+lower,Submodule.add_mem _ hC hlower,?_⟩
  intro j
  rw [profileIdentity,map_add]
  have hh : read dret j+actualLocalRead vec prefix suffix j lower+err j -
      (actualLocalRead vec prefix suffix j C+
        actualLocalRead vec prefix suffix j lower) =
      (read dret j-actualLocalRead vec prefix suffix j C)+err j := by abel
  rw [hh]
  calc
    _ ≤ ‖read dret j-actualLocalRead vec prefix suffix j C‖+‖err j‖ :=
      norm_add_le _ _
    _ ≤ 2*(d:ℝ)*‖dret‖*κ+κ := add_le_add (hread j) (profileResidual j)
    _ = _ := by ring

end
end TargetReconstruction.Rotation.ActualOriginal
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualMeasuredColumnErrors
#print axioms TargetReconstruction.Rotation.ActualOriginal.actualOneInputProfileRetune
