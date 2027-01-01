import TargetCenteredSusceptibility.Raw

/-! Implementing the blocked index condition on the doubled lattice. -/

namespace TargetCenteredSusceptibility
namespace DoubledMassNativeReparam
open Paper Matrix MeasureTheory Polynomial
open DoubledMassTarget DoubledMassNativeJets DoubledMassNativePhase
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+}

theorem nativeSecondJet_of_guard (N : ℕ+) (β : ℝ) (c : SU2 → ℝ)
    (hz : vacuumZ N β c ≠ 0)
    (h0 : Integrable (nativeDensity β c (1 : Grassmann N)) (gaugeMeasure (N*2)))
    (h1 : Integrable (nativeDensity β c (bareAddMark N)) (gaugeMeasure (N*2)))
    (h2 : Integrable (nativeDensity β c ((1/2:ℂ) • (bareAddMark N)^2)) (gaugeMeasure (N*2)))
    (hs : ∀ U : GaugeField (N*2), wilsonWeight β c U ≠ 0 →
        Regular (fermionLinks U) ∧ ∃ k : ℤ,
        latticeIndex (fun _ => ((N.val/2:ℕ):ZMod N.val)) (fermionLinks U)=4*k) :
    NativeSecondJet N β c := by
  obtain ⟨hfirst,hsecond⟩ := native_raw_jets N β c hz h0 h2 hs
  have e := targetCenterFromRawJets N β c hz h0 h1 h2 hfirst hsecond
  unfold NativeSecondJet
  have h := DoubledMassJet.literalSixVolumeShift (Fintype.card (Lattice N)) (actualCenterSecond N β c)
  linear_combination h-e

/-- The support condition uses the threshold returned by the original index theorem. -/
theorem blocked_nativeSecondJet :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ ε > (0:ℝ), ∀ (M : ℕ+)
      (β : ℝ) (c : SU2 → ℝ),
      vacuumZ (M*2*B) β c ≠ 0 →
      Integrable (nativeDensity β c (1 : Grassmann (M*2*B))) (gaugeMeasure (M*2*B*2)) →
      Integrable (nativeDensity β c (bareAddMark (M*2*B))) (gaugeMeasure (M*2*B*2)) →
      Integrable (nativeDensity β c ((1/2:ℂ) • (bareAddMark (M*2*B))^2)) (gaugeMeasure (M*2*B*2)) →
      (∀ U : GaugeField (M*2*B*2), wilsonWeight β c U ≠ 0 →
        ∀ x i j, i ≠ j → ‖(plaquette U x i j).val-1‖ ≤ ε) →
      NativeSecondJet (M*2*B) β c := by
  obtain ⟨b,H⟩ := index_multiple
  refine ⟨b,fun B hB => ?_⟩
  obtain ⟨ε,hε,A⟩ := H B hB
  refine ⟨ε,hε,fun M β c hz h0 h1 h2 guard => ?_⟩
  apply nativeSecondJet_of_guard _ _ _ hz h0 h1 h2
  intro U hw
  exact A M _ U (guard U hw)

end
end DoubledMassNativeReparam
end TargetCenteredSusceptibility

#print axioms TargetCenteredSusceptibility.DoubledMassNativeReparam.nativeSecondJet_of_guard
#print axioms TargetCenteredSusceptibility.DoubledMassNativeReparam.blocked_nativeSecondJet
