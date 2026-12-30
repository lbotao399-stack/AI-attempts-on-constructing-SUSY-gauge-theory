import WilsonPatch.Dominance
import WilsonPatch.HotScale
import WilsonPatch.ScalarRemoval

/-!
# Two-sided tails before cancellations in any bounded profile pair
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



open XuGap.MagneticMixedDerivatives947 (MagCoord)
open XuGap.MagneticFock947
variable {f g : MagCoord → ℝ} {s : Set (Config b.side)}

def discarded (K B : ℝ) (b : Micro S) (A : Config b.side) : Prop :=
  action A ≤ thresholdEnergy K b.side ∨
  hotCost K B b.β b.side * (b.side:ℝ)^4 ≤ b.β * action A

theorem discard_measurable (K B : ℝ) (b : Micro S) :
    MeasurableSet {A | discarded K B b A} :=
  (isClosed_le (action_cont _) continuous_const).measurableSet.union
    (isClosed_le continuous_const (continuous_const.mul (action_cont _))).measurableSet

theorem dominated_hot {z : Column b} (a : budget K z)
    (f : Column b) (q : f.scale ≤ z.scale) (r : b.β ≤ B*(b.side:ℝ)^2)
    (m : MeasurableSet s)
    (h : ∀ A ∈ s, hotCost K B b.β b.side * (b.side:ℝ)^4 ≤ b.β * action A) :
    (∫ A in s, f.density A ∂linkMeasure b.side) ≤ exp (-2*(b.side:ℝ)^4) * z.integral := by
  have c := b.nonneg
  refine tilt_cap a f q m (show 0 ≤ b.β/2 by positivity) ?_ (hot_saving c r K)
  intro A d
  linarith only [h A d]

theorem double_tail (n : ℕ) [NeZero n] :
    exp (-2*(n:ℝ)^4) + exp (-2*(n:ℝ)^4) ≤ exp (-(n:ℝ)^4) := by
  have t := mul_le_mul_of_nonneg_right (small_factor n) (Real.exp_pos (-(n:ℝ)^4)).le
  rw [show -2*(n:ℝ)^4 = -(n:ℝ)^4 + -(n:ℝ)^4 by ring,Real.exp_add]
  linarith only [t]

theorem dominated_window {z : Column b} (a : budget K z)
    (f : Column b) (q : f.scale ≤ z.scale) (p : 2 ≤ b.side) (r : b.β ≤ B*(b.side:ℝ)^2)
    (m : MeasurableSet s) (h : ∀ A ∈ s, discarded K B b A) :
    (∫ A in s, f.density A ∂linkMeasure b.side) ≤ exp (-(b.side:ℝ)^4) * z.integral := by
  let t := {A : Config b.side | action A ≤ thresholdEnergy K b.side}
  have u : MeasurableSet t := (isClosed_le (action_cont _) continuous_const).measurableSet
  rw [←integral_inter_add_diff u (density_integrable f).integrableOn]
  refine (add_le_add
    (dominated_cold a f q p (m.inter u) (fun _ e => e.2))
    (dominated_hot a f q r (m.diff u) (fun A e => (h A e.1).resolve_left e.2))).trans ?_
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right (double_tail _) a.positive.le

#print axioms XuGap.MagneticGrid.WilsonPatch.discarded
#print axioms XuGap.MagneticGrid.WilsonPatch.discard_measurable
#print axioms XuGap.MagneticGrid.WilsonPatch.dominated_hot
#print axioms XuGap.MagneticGrid.WilsonPatch.double_tail
#print axioms XuGap.MagneticGrid.WilsonPatch.dominated_window

end XuGap.MagneticGrid.WilsonPatch
