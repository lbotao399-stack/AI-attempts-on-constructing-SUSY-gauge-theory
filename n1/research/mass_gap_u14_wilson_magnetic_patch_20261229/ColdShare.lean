import WilsonPatch.ColdScale

/-!
# Exponential suppression of the entire low-action tail without any gauge fixing
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Link linkMeasure)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
variable {S : MagneticScales}
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {b : Micro S} {n M : ℕ} [NeZero n] {p : PatchChoice} {K D B β r t : ℝ}
open Real (exp log)



theorem cold_event {z : Column b} (a : budget K z) (p : 2 ≤ b.side)
    {s : Set (Config b.side)} (m : MeasurableSet s)
    (h : ∀ A ∈ s, action A ≤ thresholdEnergy K b.side) :
    share z s ≤ exp (-(b.side:ℝ)^4) := by
  have t : 0 < newTilt K b.side := Real.exp_pos _
  refine (tilt_share_bound a t.le m ?_).trans (Real.exp_le_exp.mpr (cold_saving p K))
  intro A e
  refine le_trans (mul_le_mul_of_nonneg_right (sub_le_self _ b.nonneg) (action_nonneg A)) ?_
  exact (mul_le_mul_of_nonneg_left (h A e) t.le).trans_eq (tilt_product K _)

theorem cold_tail {z : Column b} (a : budget K z) (p : 2 ≤ b.side) :
    share z {A | action A ≤ thresholdEnergy K b.side} ≤ exp (-(b.side:ℝ)^4) :=
  cold_event a p (isClosed_le (action_cont _) continuous_const).measurableSet (fun _ e => e)

theorem threshold_diverges (K : ℝ) :
    Tendsto (thresholdEnergy K) atTop atTop := by
  have p := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  exact Real.tendsto_exp_atTop.comp (tendsto_atTop_add_const_left _ _
    (p.const_mul_atTop (by norm_num : (0:ℝ) < 2)))

theorem fixed_energy_tail (K D : ℝ) : ∃ N : ℕ,
    ∀ {S : MagneticScales} {b : Micro S} (z : Column b), budget K z → N ≤ b.side →
      share z {A | action A ≤ D} ≤ exp (-(b.side:ℝ)^4) := by
  obtain ⟨J,h⟩ := eventually_atTop.1 ((threshold_diverges K).eventually (eventually_ge_atTop D))
  refine ⟨max J 2,?_⟩
  intro S b z a p
  apply cold_event a (by omega) (isClosed_le (action_cont _) continuous_const).measurableSet
  exact fun A m => le_trans (show action A ≤ D from m) (h b.side (by omega))

#print axioms XuGap.MagneticGrid.WilsonPatch.cold_event
#print axioms XuGap.MagneticGrid.WilsonPatch.cold_tail
#print axioms XuGap.MagneticGrid.WilsonPatch.threshold_diverges
#print axioms XuGap.MagneticGrid.WilsonPatch.fixed_energy_tail

end XuGap.MagneticGrid.WilsonPatch
