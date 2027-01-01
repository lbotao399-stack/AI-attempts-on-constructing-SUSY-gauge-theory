import TargetCenteredSusceptibility.Support
import Paper.Step03

/-! Integrability of the three raw coefficients and nonvanishing of the original vacuum. -/

namespace TargetCenteredSusceptibility
namespace DoubledMassNativeIntegrability
open Paper MeasureTheory
open DoubledMassTarget DoubledMassNativeReparam
open scoped ComplexOrder Matrix.Norms.L2Operator
noncomputable section

theorem nativeDensity_integrable (N : ℕ+) (β : ℝ) (c : SU2 → ℝ)
    (hc : IsCutoff c) (A : Grassmann N) :
    Integrable (nativeDensity β c A) (gaugeMeasure (N*2)) := by
  exact (Paper.step03 (N:=N)).2.2.2 β c hc (fun _ => A) (Paper.tame_const A)

theorem literal_three_integrable (N : ℕ+) (β : ℝ) (c : SU2 → ℝ)
    (hc : IsCutoff c) :
    Integrable (nativeDensity β c (1 : Grassmann N)) (gaugeMeasure (N*2)) ∧
    Integrable (nativeDensity β c (bareAddMark N)) (gaugeMeasure (N*2)) ∧
    Integrable (nativeDensity β c ((1/2:ℂ) • (bareAddMark N)^2)) (gaugeMeasure (N*2)) :=
  ⟨nativeDensity_integrable N β c hc _,
   nativeDensity_integrable N β c hc _,
   nativeDensity_integrable N β c hc _⟩

/-- Nonvanishing from Step 3 on the original massless field. -/
theorem nativeVacuum_ne (N : ℕ+) (β : ℝ) (c : SU2 → ℝ)
    (hc : IsCutoff c) : vacuumZ N β c ≠ 0 := by
  have hp := ((Paper.step03 (N:=N)).2.2.1 β c hc).2.1
  intro hz
  change latticeIntegral (N:=N) β c (fun _ => 1) = 0 at hz
  rw [hz,zero_div] at hp
  exact (lt_irrefl (0:ℂ)) hp

theorem nativeSecondJet_of_cutoff_guard (N : ℕ+) (β : ℝ) (c : SU2 → ℝ)
    (hc : IsCutoff c)
    (hs : ∀ U : GaugeField (N*2), wilsonWeight β c U ≠ 0 →
        Regular (fermionLinks U) ∧ ∃ k : ℤ,
        latticeIndex (fun _ => ((N.val/2:ℕ):ZMod N.val)) (fermionLinks U)=4*k) :
    NativeSecondJet N β c := by
  obtain ⟨h0,h1,h2⟩ := literal_three_integrable N β c hc
  exact nativeSecondJet_of_guard N β c (nativeVacuum_ne N β c hc) h0 h1 h2 hs

/-- The support radius here depends on the blocking factor. The theorem below does not require a bound for the marked RG recursion. -/
theorem blocked_nativeSecondJet_of_cutoff :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ ε > (0:ℝ), ∀ (M : ℕ+)
      (β : ℝ) (c : SU2 → ℝ), IsCutoff c →
      (∀ U : GaugeField (M*2*B*2), wilsonWeight β c U ≠ 0 →
        ∀ x i j, i ≠ j → ‖(plaquette U x i j).val-1‖ ≤ ε) →
      NativeSecondJet (M*2*B) β c := by
  obtain ⟨b,H⟩ := index_multiple
  refine ⟨b,fun B hB => ?_⟩
  obtain ⟨ε,hε,A⟩ := H B hB
  refine ⟨ε,hε,fun M β c hc guard => ?_⟩
  apply nativeSecondJet_of_cutoff_guard _ _ _ hc
  intro U hw
  exact A M _ U (guard U hw)

end
end DoubledMassNativeIntegrability
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.DoubledMassNativeIntegrability.nativeDensity_integrable
#print axioms TargetCenteredSusceptibility.DoubledMassNativeIntegrability.literal_three_integrable
#print axioms TargetCenteredSusceptibility.DoubledMassNativeIntegrability.nativeVacuum_ne
#print axioms TargetCenteredSusceptibility.DoubledMassNativeIntegrability.nativeSecondJet_of_cutoff_guard
#print axioms TargetCenteredSusceptibility.DoubledMassNativeIntegrability.blocked_nativeSecondJet_of_cutoff
