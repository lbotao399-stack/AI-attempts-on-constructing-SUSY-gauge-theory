import D4Bridge.AnnularMeasurement

/-! The ordinary dotted Ward identity passes to each fixed annulus. The two spectators can have different radii of definition. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate ContDiff ENat

set_option synthInstance.maxHeartbeats 180000


variable {I V : Type} [AddCommGroup V] [Module ℂ V] {A₀ : SiteData I V}
    {i : I} {r : ℝ} {x : Momentum}
variable {s : ℕ → ℝ} {P₀ : Separated I V} {y : V}
theorem annular_transport {q p : Module.End ℂ V} (W : SiteWard P₀ A₀ q p)
    (pos : ∀ n, 0 < s n) (hs : Tendsto s atTop (𝓝 0)) (hy : q y = 0)
    (h : AnnularShape) (v : V) (i : I) :
    ∀ᶠ n in atTop, annularMeasurement A₀ s y h (q v) n i =
      annularMeasurement A₀ s y h v n (W.move i) := by
  filter_upwards [fits_eventually A₀ i pos hs, fits_eventually A₀ (W.move i) pos hs] with n a b
  rw [annular_read,annular_read,shape_read a,shape_read b]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : onAnnulus x
  · simp only [siteResponse,W.two i _ (annular_separated a hx) (annular_separated b hx) v y,
      hy,map_zero,add_zero]
  · simp only [(shape_absent h.property hx).eq_of_nhds,zero_mul]

#print axioms XuGap.NativeSchwartz.annular_transport
end XuGap.NativeSchwartz
