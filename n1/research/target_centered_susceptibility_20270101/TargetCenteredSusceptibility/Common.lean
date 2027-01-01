import TargetCenteredSusceptibility.Even

/-! A cutoff fixed before the period, the cutoff depth, the bare coupling and all mass readings. -/

namespace TargetCenteredSusceptibility
open Paper Filter MeasureTheory Polynomial
open scoped Matrix.Norms.L2Operator ComplexOrder BigOperators Topology
open DoubledMassNativeJets DoubledMassNativePhase DoubledMassNativeReparam
open DoubledMassTarget DoubledMassNativeIntegrability
noncomputable section
variable {N : ℕ+} {c : SU2 → ℝ}

theorem radii :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ R > (0:ℝ), ∀ r ∈ Set.Ioc (0:ℝ) R,
      IsCutoff (collar r) ∧ ∀ M : ℕ+, OnSupport (M*2*B) (collar r) := by
  obtain ⟨b,h⟩ := simultaneous
  refine ⟨b,fun B t => ?_⟩
  obtain ⟨ε,a,k⟩ := h B t
  refine ⟨min ε (1/1000),lt_min a (by norm_num),fun r hr => ?_⟩
  exact ⟨suitable hr.1 (hr.2.trans (min_le_right _ _)),
    k _ (fun g w => (outer hr.1 g w).le.trans (hr.2.trans (min_le_left _ _)))⟩

theorem common :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ c : SU2 → ℝ, IsCutoff c ∧
      (∀ g, c g ≤ 1) ∧ (∃ δ > (0:ℝ), ∀ g : SU2, ‖g.val-1‖ ≤ δ → c g = 1) ∧
      ∀ N : ℕ+, (∃ M : ℕ+, N = M*2*B) → ∀ β : ℝ,
        vacuumZ N β c ≠ 0 ∧
        (∀ x : Lattice N, ∀ u : Bool, expectation β c (fun U =>
          latticeField x U (.bilinear u)) = 0) ∧
        (∀ t : ℂ, (nativePoly N β c true).eval t = actualCenterPartition N β c t) ∧
        (∀ j : ℕ, Odd j → (nativePoly N β c true).coeff j = 0) ∧
        (nativePoly N β c true).coeff 2 =
          actualShiftSecond N β c + 3 * (Fintype.card (Lattice N) : ℂ) := by
  obtain ⟨b,h⟩ := radii
  refine ⟨b,fun B t => ?_⟩
  obtain ⟨r,a,k⟩ := h B t
  obtain ⟨hc,q⟩ := k r ⟨a,le_rfl⟩
  refine ⟨collar r,hc,fun _ => Real.smoothTransition.le_one _,
    ⟨r/2,half_pos a,inner a⟩,?_⟩
  rintro _ ⟨M,rfl⟩ β
  exact ⟨nativeVacuum_ne _ β _ hc, first_bilinears (q M) β,
    center_all _ β hc,fun _ w => odd_zero hc (q M) β w,contact hc (q M) β⟩

end
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.radii
#print axioms TargetCenteredSusceptibility.common
