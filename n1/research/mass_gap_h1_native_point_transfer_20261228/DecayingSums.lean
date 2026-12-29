import D4Bridge.DecayingSpan

/-! Basic operations on two pairs of fields that agree up to exponentially decreasing coefficients. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical
variable {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
variable {f f' g g' : ℝ → V}
theorem decay_add (a : (fun t => f t - f' t) ∈ decayingSpan V)
    (b : (fun t => g t - g' t) ∈ decayingSpan V) :
    (fun t => f t + g t - (f' t + g' t)) ∈ decayingSpan V := by
  simp only [add_sub_add_comm]
  exact (decayingSpan V).add_mem a b

theorem decay_sub (a : (fun t => f t - f' t) ∈ decayingSpan V)
    (b : (fun t => g t - g' t) ∈ decayingSpan V) :
    (fun t => (f t - g t) - (f' t - g' t)) ∈ decayingSpan V := by
  have q : (fun t => (f t - g t) - (f' t - g' t)) =
      (fun t => f t - f' t) - (fun t => g t - g' t) := by
    funext t
    rw [Pi.sub_apply]
    abel
  rw [q]
  exact (decayingSpan V).sub_mem a b

theorem decay_radius (a : (fun t => f t - f' t) ∈ decayingSpan V) :
    (fun t => radiusC t • f t - radiusC t • f' t) ∈ decayingSpan V := by
  simp only [← smul_sub]
  exact decaying_radius a

#print axioms XuGap.NativeSchwartz.decay_add
#print axioms XuGap.NativeSchwartz.decay_sub
#print axioms XuGap.NativeSchwartz.decay_radius
end XuGap.NativeSchwartz
