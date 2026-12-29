import MeasuredLift
import RetainedReading

/-!
# A Borel family read by pointwise continuous functionals

The hypothesis identifies only the countable, cutoff Fourier modes.
The bound identifies each varying test up to almost everywhere equality.
There is no common exceptional set over all members of the test family.
-/
noncomputable section
open UnitAddTorus MeasureTheory Finset
namespace E07.Review
variable {W V A U : Type*} [MeasurableSpace W] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {μ : Measure W} {p h : ℕ} {C b : ℝ}

set_option maxHeartbeats 1000000 in
theorem lift_identified (s : Finset A) (K : Set (UnitAddTorus (Fin p)))
    (T : A → boxSpace K →ₗ[ℂ] Lp V 1 μ) (common : BoxBound h s T b)
    (hC : 0 ≤ C) (hb : 0 ≤ b)
    (M : Jet p) (d : SmoothJet M) (off : ∀ x, x ∉ K → M [] x = 0)
    (J : U → W → Jet p) (hd : ∀ u w, SmoothJet (J u w))
    (hm : ∀ u x, Measurable (fun w => J u w [] x))
    (bound : ∀ u w a, a.length ≤ h + (p+1) → ‖J u w a‖ ≤ C)
    (D : A → W → (smoothSpace p h →L[ℂ] V))
    (sample : ∀ i ∈ s, ∀ v : Fin p → ℤ, ∀ᵐ w ∂μ,
      T i (multiplyCutoff h M d off (smoothMode h v)) w = D i w (smoothMode h v)) :
    ∃ g : A → U → Lp V 1 μ,
      (∀ i ∈ s, ∀ u, ⇑(g i u) =ᵐ[μ] (fun w => D i w (smoothTest h (J u w) (hd u w)))) ∧
      ∑ i ∈ s, sSup (Set.range (fun u => sSup (partitionValues (densityMeasure (g i u))))) ≤
        b * liftCost h M C := by
  let m := fun i v => T i (multiplyCutoff h M d off (smoothMode h v))
  let r := fun i u v => retainedMode μ (J u) (fun w => hd u w _) (hm u) (bound u) v (m i v)
  obtain ⟨summ,est⟩ := measured_lift s K T common hC hb M d off J (fun u w => hd u w _) hm bound
  refine ⟨fun i u => ∑' v, r i u v, ?_, est⟩
  intro i hi u
  exact retained_reading (J u) hC (hd u) (hm u) (bound u) (D i) (m i) (sample i hi)
    (summ i hi u).2

#print axioms E07.Review.lift_identified
end E07.Review
