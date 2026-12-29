import BorelAssignment
import VariationNorm
import SupportedLimit

/-!
# A supported Borel estimate on the measured lift

The smooth cutoff is applied before measurement. Borel multiplication
acts afterwards on the density of each measured output.
-/
noncomputable section
open UnitAddTorus MeasureTheory Finset
namespace E07.Review
variable {W V A U : Type*} [MeasurableSpace W] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {μ : Measure W} {p h : ℕ} {C b : ℝ}

theorem measured_lift (s : Finset A) (K : Set (UnitAddTorus (Fin p)))
    (T : A → boxSpace K →ₗ[ℂ] Lp V 1 μ) (common : BoxBound h s T b)
    (hC : 0 ≤ C) (hb : 0 ≤ b)
    (M : Jet p) (d : SmoothJet M) (off : ∀ x, x ∉ K → M [] x = 0)
    (J : U → W → Jet p) (hd : ∀ u w, IsJet (h + (p+1)) (J u w))
    (hm : ∀ u x, Measurable (fun w => J u w [] x))
    (bound : ∀ u w a, a.length ≤ h + (p+1) → ‖J u w a‖ ≤ C) :
    let m := fun i v => T i (multiplyCutoff h M d off (smoothMode h v))
    let r := fun i u v => retainedMode μ (J u) (hd u) (hm u) (bound u) v (m i v)
    (∀ i ∈ s, ∀ u, Summable (fun v => ‖r i u v‖) ∧ Summable (r i u)) ∧
    ∑ i ∈ s, sSup (Set.range (fun u =>
      sSup (partitionValues (densityMeasure (∑' v, r i u v))))) ≤ b * liftCost h M C := by
  let m := fun i v => T i (multiplyCutoff h M d off (smoothMode h v))
  have est := borel_assignment s m J (smoothMode h) hC (K := (2*Real.pi)^h) (by positivity)
    (b := b * (2^h * ‖window h M‖)) (by positivity) hd hm bound
    (fun v => common.pull_cutoff hb M d off _) (fun v => window_growth h v)
  simp only [variation_eq_norm,liftCost,← mul_assoc]
  simpa only [m,← mul_assoc] using est

#print axioms E07.Review.measured_lift
end E07.Review
