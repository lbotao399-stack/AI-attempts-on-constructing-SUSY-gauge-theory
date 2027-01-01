import ChargeLimit.Bulk.Cube
import ChargeLimit.TreeHaarGauge
import ChargeLimit.MinorPartition

/-! The signed vacuum scalar has exactly the gauge-invariant coarse marginal, including zero-weight configurations. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open LocalHaar (Space put)
open TreeHaar (Free fill)
open Force (chord faces)
open Fluctuation (pf)
variable {N : ℕ+} {β r s t a b d k u l : ℝ} {c : SU2 → ℝ} {V : GaugeField N}
  {U : GaugeField (N*2)} {F : Links (Free N)} {A : Tree.Links N} {W : LocalHaar.Window}

lemma marginal_vacuum (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    (∫ V, Thermal.Signed.density β c V ∂law (Edge N)) = Minor.fermionic N β c := by
  have h := Push.empty_word N β hc
  rw [Contact.vacuum_eq N β hc,Thermal.Signed.vac_eq N β hc] at h
  exact Complex.ofReal_injective (mul_right_cancel₀ mass_ne h.symm)

lemma invariant (β : ℝ) (hc : IsCutoff c) (g : Links (Lattice N)) (V : GaugeField N) :
    Thermal.Signed.density β c (gaugeTransform g V) = Thermal.Signed.density β c V := by
  rw [Thermal.Signed.density,Thermal.Signed.density,TreeHaar.invariant g β hc]
  by_cases h : TreeHaar.density β c V = 0
  · rw [h,zero_mul,zero_mul]
  rw [gluino_gauge _ _ _ (TreeHaar.regular hc h),Matrix.mul_zero,Matrix.zero_mul]

lemma shifted (β r : ℝ) (hc : IsCutoff c) (g : Links (Lattice N)) :
    cube β c r N =
      ∫ V, bump (2*r) (gaugeTransform g V) * Thermal.Signed.density β c V ∂law (Edge N) := by
  change (∫ V, localized β c r V ∂gaugeMeasure N) = _
  conv_lhs =>
    rw [← (gauge_preserves g).map_eq,integral_map (gauge_preserves g).measurable.aemeasurable
      (local_cont β r hc).aestronglyMeasurable]
  simp only [localized,invariant β hc]
  rfl

end ChargeLimit.Bulk
