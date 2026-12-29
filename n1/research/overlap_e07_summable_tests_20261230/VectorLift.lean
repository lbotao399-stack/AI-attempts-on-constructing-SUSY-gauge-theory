import VectorBox
import VectorAssignment
import SupportedLimit

/-!
# Supported vector-measure lift at the same derivative order

Only the common local variation estimate is supplied. The conclusion
uses a different test supremum for each assignment.
-/
noncomputable section
open UnitAddTorus MeasureTheory Finset
namespace E07.Review
variable {W V A U : Type} [MeasurableSpace W] [NormedAddCommGroup V] [NormedSpace ℂ V]
    [CompleteSpace V] {p h : ℕ} {C b : ℝ}

theorem vector_lift (s : Finset A) (K : Set (UnitAddTorus (Fin p)))
    (T : A → boxSpace K →ₗ[ℂ] VectorMeasure W V) (common : VectorBoxBound h s T b)
    (hC : 0 ≤ C) (hb : 0 ≤ b)
    (M : Jet p) (d : SmoothJet M) (off : ∀ x, x ∉ K → M [] x = 0)
    (J : U → W → Jet p) (hd : ∀ u w, IsJet (h + (p+1)) (J u w))
    (hm : ∀ u x, Measurable (fun w => J u w [] x))
    (bound : ∀ u w a, a.length ≤ h + (p+1) → ‖J u w a‖ ≤ C) :
    let m := fun i v => T i (multiplyCutoff h M d off (smoothMode h v))
    ∃ g : A → U → VectorMeasure W V,
      (∀ i ∈ s, ∀ u, WeightedSum (m i) (fun v => budget (m i v))
        (fun v w => mFourierCoeff (J u w []) v) (g i u) ∧
          VariationBound (g i u) (budget (g i u))) ∧
      ∑ i ∈ s, sSup (Set.range (fun u => budget (g i u))) ≤ b * liftCost h M C := by
  let m := fun i v => T i (multiplyCutoff h M d off (smoothMode h v))
  have est := vector_assignment s m J (smoothMode h) hC (K := (2*Real.pi)^h) (by positivity)
    (b := b * (2^h * ‖window h M‖)) (by positivity) hd hm bound
    (fun v => common.cutoff hb M d off _) (fun v => window_growth h v)
  simpa only [m,liftCost,← mul_assoc] using est

#print axioms E07.Review.vector_lift
end E07.Review
