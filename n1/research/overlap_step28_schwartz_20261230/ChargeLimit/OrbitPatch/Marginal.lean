import ChargeLimit.OrbitPatch.Plaquettes

/-! The exact fiber of the two-link map. Coarse displacement does not amplify when the free coordinates are held fixed. -/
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

lemma fill_dist (F : Links (Free N)) (h : dist V W ≤ r) :
    dist (fill V F) (fill W F) ≤ r := by
  have hr := dist_nonneg.trans h
  refine (dist_pi_le_iff hr).mpr fun e => ?_
  rcases TreeHaar.cases_edge e with ⟨p,rfl⟩|⟨p,rfl⟩|⟨p,rfl⟩
  · rw [TreeHaar.branch_fill,TreeHaar.branch_fill,dist_self]
    exact hr
  · rw [TreeHaar.last,TreeHaar.last]
    exact (dist_le_pi_dist V W p).trans h
  rw [TreeHaar.free,TreeHaar.free,dist_self]
  exact hr

def marginal (w : GaugeField (N*2) → ℝ) (V : GaugeField N) :=
  ∫ F, w (fill V F) ∂law (Free N)

lemma part (hw : Continuous w) (V : GaugeField N) :
    Continuous fun F => w (fill V F) := hw.comp (TreeHaar.section_cont V)

lemma marginal_cont (hw : Continuous w) : Continuous (marginal w) := by
  have he : Continuous (Function.uncurry (fun V : GaugeField N =>
      fun F => w (fill V F))) := hw.comp (TreeHaar.fill_cont N)
  simpa only [MeasureTheory.setIntegral_univ] using!
    continuous_parametric_integral_of_continuous (μ:=law (Free N)) he isCompact_univ

lemma marginal_fixed (hw : Continuous w) (hi : Fixed w) : Fixed (marginal w) := by
  intro g V
  have he (F : Links (Free N)) :
      w (fill (gaugeTransform g V) (TreeHaar.act g F)) = w (fill V F) := by
    rw [TreeHaar.commute,hi]
  rw [marginal,← (TreeHaar.act_law g).map_eq,
    integral_map (TreeHaar.act_law g).measurable.aemeasurable
      (part hw _).aestronglyMeasurable]
  simp only [he,marginal]

end ChargeLimit.OrbitPatch
