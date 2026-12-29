import Representatives
import SmoothWindow

/-!
# Reading the retained test inside the measured functional

The mode samples must admit pointwise representatives of order h.
Their bounds can depend on the point and need no uniform majorant.
The conclusion identifies the output in L¹ for each supplied test.
-/
noncomputable section
open MeasureTheory UnitAddTorus
namespace E07.Review
variable {W V : Type*} [MeasurableSpace W] [NormedAddCommGroup V]
    [NormedSpace ℂ V] {μ : Measure W} {p h : ℕ} {C : ℝ}

theorem retained_reading (J : W → Jet p) (hC : 0 ≤ C)
    (hd : ∀ w, SmoothJet (J w))
    (hm : ∀ x, Measurable (fun w => J w [] x))
    (bound : ∀ w a, a.length ≤ h + (p+1) → ‖J w a‖ ≤ C)
    (D : W → (smoothSpace p h →L[ℂ] V))
    (m : (Fin p → ℤ) → Lp V 1 μ)
    (sample : ∀ v, ∀ᵐ w ∂μ, m v w = D w (smoothMode h v))
    (summ : Summable (fun v => retainedMode μ J (fun w => hd w _) hm bound v (m v))) :
    ⇑(∑' v, retainedMode μ J (fun w => hd w _) hm bound v (m v)) =ᵐ[μ]
      (fun w => D w (smoothTest h (J w) (hd w))) := by
  apply series_representatives summ.hasSum
  have ae (v : Fin p → ℤ) : ∀ᵐ w ∂μ,
      (retainedMode μ J (fun w => hd w _) hm bound v (m v)) w =
        mFourierCoeff (J w []) v • m v w :=
    densityAction_ae (borel_coefficient J hm v) (fun w => jet_envelope (hd w _) (bound w) v)
      (m v)
  filter_upwards [ae_all_iff.mpr sample,ae_all_iff.mpr ae] with w e a
  have b := (D w).hasSum (smooth_series (hd w) hC (bound w))
  simpa only [a,e,map_smul] using b

#print axioms E07.Review.retained_reading
end E07.Review
