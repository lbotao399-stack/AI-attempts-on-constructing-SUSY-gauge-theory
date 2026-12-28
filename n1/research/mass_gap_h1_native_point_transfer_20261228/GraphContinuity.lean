import D4Bridge.SmoothGraph
import XuGap.PointForm

/-! Continuity in both graph variables uses the original point forms and their own orders of growth. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped BoundedContinuousFunction
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (R : UnitResolution H)
theorem seminorm_converges {z : smoothGraph R} {x : ℕ → smoothGraph R}
    (h : Tendsto x atTop (𝓝 z)) (p : ℕ) :
    Tendsto (fun n => R.pieces.p p (graphRead R (x n) - graphRead R z)) atTop (𝓝 0) := by
  have c : Continuous (fun y : smoothGraph R => y.val.2 p) :=
    (continuous_apply p).comp continuous_subtype_val.snd
  have t := (c.tendsto z).comp h
  refine squeeze_zero (fun n => apply_nonneg _ _) (fun n => ?_)
    (tendsto_iff_norm_sub_tendsto_zero.mp t)
  rw [← map_sub]
  exact graph_seminorm R (x n - z) p

theorem graph_form (P : PointForm R.pieces) (k : Momentum) :
    Continuous fun z : smoothGraph R × smoothGraph R =>
      P.read k (graphRead R z.1) (graphRead R z.2) := by
  letI : FirstCountableTopology (smoothGraph R) :=
    inferInstanceAs (FirstCountableTopology ↥(smoothGraph R : Set (H × (ℕ → ℕ →ᵇ H))))
  apply SeqContinuous.continuous
  intro x z h
  obtain ⟨d,hd,b⟩ := P.approximate (seminorm_converges R ((continuous_fst.tendsto z).comp h) (P.m+2))
    (seminorm_converges R ((continuous_snd.tendsto z).comp h) (P.m+2))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => b n k) hd)

theorem metrizable_baire (X : Type) [TopologicalSpace X]
    [TopologicalSpace.IsCompletelyMetrizableSpace X] : BaireSpace X := by
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable X
  infer_instance

theorem graph_baire [CompleteSpace H] : BaireSpace (smoothGraph R) := by
  letI : TopologicalSpace.IsCompletelyMetrizableSpace (smoothGraph R) :=
    (graph_closed R).isCompletelyMetrizableSpace
  exact metrizable_baire (smoothGraph R)

#print axioms XuGap.NativeSchwartz.seminorm_converges
#print axioms XuGap.NativeSchwartz.graph_form
#print axioms XuGap.NativeSchwartz.metrizable_baire
#print axioms XuGap.NativeSchwartz.graph_baire
end XuGap.NativeSchwartz
