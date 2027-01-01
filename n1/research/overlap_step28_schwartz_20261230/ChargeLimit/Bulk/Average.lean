import ChargeLimit.Bulk.Invariant

/-! Sitewise Haar averaging extracts the small fraction of a gauge orbit that meets the localized cube. -/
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

abbrev rotations (N : ℕ+) := law (Lattice N)

def overlap (r : ℝ) (V : GaugeField N) :=
  ∫ g, bump (2*r) (gaugeTransform g V) ∂rotations N

lemma gauge_cont (N : ℕ+) :
    Continuous (fun p : Links (Lattice N) × GaugeField N => gaugeTransform p.1 p.2) := by
  unfold gaugeTransform
  fun_prop

lemma overlap_cont (r : ℝ) (N : ℕ+) : Continuous (overlap (N:=N) r) := by
  have h : Continuous (fun p : GaugeField N × Links (Lattice N) =>
      gaugeTransform p.2 p.1) := by
    unfold gaugeTransform
    fun_prop
  have hh := (bump_cont (Edge N) (2*r)).comp h
  change Continuous (Function.uncurry (fun V : GaugeField N => fun g : Links (Lattice N) =>
    bump (2*r) (gaugeTransform g V))) at hh
  simpa only [MeasureTheory.setIntegral_univ] using!
    continuous_parametric_integral_of_continuous (μ:=rotations N) hh isCompact_univ

lemma average (N : ℕ+) (β r : ℝ) (hc : IsCutoff c) :
    cube β c r N =
      ∫ V, overlap r V * Thermal.Signed.density β c V ∂law (Edge N) := by
  have hh : Continuous (Function.uncurry (fun g : Links (Lattice N) => fun V : GaugeField N =>
      bump (2*r) (gaugeTransform g V) * Thermal.Signed.density β c V)) :=
    ((bump_cont (Edge N) (2*r)).comp (gauge_cont N)).mul ((marginal (N:=N) β hc).comp continuous_snd)
  have hi := hh.integrable_of_hasCompactSupport (μ:=(rotations N).prod (law (Edge N)))
    (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ _g, cube β c r N ∂rotations N := by simp
    _ = _ := by
      conv_lhs =>
        arg 2
        ext g
        rw [shifted β r hc g]
      rw [integral_integral_swap hi]
      simp only [overlap,integral_mul_const]

end ChargeLimit.Bulk
