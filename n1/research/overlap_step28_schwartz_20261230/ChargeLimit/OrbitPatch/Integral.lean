import ChargeLimit.OrbitPatch.Marginal

/-! Read every invariant fine observable via the measured coarse field and the independent tree coordinates. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.OrbitPatch

open Haar (Links law Edge)
open Force (chord)
open Bulk (count rotations bump)
variable {N : ℕ+} {r s t β δ R L : ℝ} {g h : Links (Lattice N)}
  {V W : GaugeField N} {a b u v : SU2} {f k : GaugeField N → ℝ}
open Force (loop tr energy faces)
open TreeHaar (fill Free)
variable {c : SU2 → ℝ} {U Y : GaugeField (N*2)} {p : Force.Face N} {F : Links (Free N)}

variable {w : GaugeField (N*2) → ℝ}

theorem marginal_integral (hw : Continuous w) (hi : Fixed w) (hf : Continuous f) :
    (∫ V, f V * marginal w V ∂law (Edge N)) =
      ∫ U, f (fermionLinks U) * w U ∂gaugeMeasure (N*2) := by
  let φ := fun z : GaugeField N × Links (Free N) => f z.1 * w (fill z.1 z.2)
  have hs : Continuous φ := (hf.comp continuous_fst).mul (hw.comp (TreeHaar.fill_cont N))
  have ht := hs.integrable_of_hasCompactSupport (μ:=(gaugeMeasure N).prod (law (Free N)))
    (HasCompactSupport.of_compactSpace _)
  have he (U : GaugeField (N*2)) : φ (fermionLinks U, TreeHaar.read U) = f (fermionLinks U) * w U := by
    dsimp [φ]
    rw [TreeHaar.fill_read]
    exact congrArg (f (fermionLinks U) * ·) (hi (Forest.lift U) U)
  have h := integral_prod φ ht
  rw [← (TreeHaar.joint N).map_eq,
    integral_map (TreeHaar.joint N).measurable.aemeasurable hs.aestronglyMeasurable] at h
  simp only [he] at h
  refine Eq.trans ?_ h.symm
  exact integral_congr_ae (Eventually.of_forall fun V =>
    (integral_const_mul (μ:=law (Free N)) (f V) (fun F => w (fill V F))).symm)

theorem Room.marginal (A : Room c) (hc : IsCutoff c) (hb : 0 ≤ β)
    (hr : 4*r ≤ A.width) (h : dist V W ≤ r) :
    marginal (restricted A.width β c) V ≤ bill A N β r * TreeHaar.density β c W := by
  have hi := (part (restricted_cont A.width β hc N) V).integrable_of_hasCompactSupport
    (μ:=law (Free N)) (HasCompactSupport.of_compactSpace _)
  rw [OrbitPatch.marginal,TreeHaar.density,← integral_const_mul]
  exact integral_mono hi ((TreeHaar.integrable β hc W).const_mul _)
    fun F => A.product hc hb hr (fill_dist F h)

end ChargeLimit.OrbitPatch
