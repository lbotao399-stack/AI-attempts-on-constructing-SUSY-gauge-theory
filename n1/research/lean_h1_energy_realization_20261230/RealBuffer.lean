import RealSupport
import XuGap.BufferedState

/-!
# Euclidean time preserves the entire energy measure class
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

open Ward Energy XuGap
variable {T : Theory}

theorem commute_buffer (b : Base T) {f : FourMomentum → ℂ} (m : BoundedSymbol f) :
    b.J.read f * b.J.buffer = b.J.buffer * b.J.read f := by
  rw [JointSpectrum.buffer,← b.J.mul m bufferSymbol_bounded,← b.J.mul bufferSymbol_bounded m]
  congr 1
  funext p
  exact mul_comm _ _

theorem buffer_zero (b : Base T) (x : T.H) : b.J.buffer x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_,fun h => by rw [h,map_zero]⟩
  have e : (fun n : ℕ => b.J.cut n x) = fun _ => 0 := by
    funext n
    rw [← b.J.buffer_undo,← commute_buffer b (undoBuffer_bounded _),
      ContinuousLinearMap.mul_apply,h,map_zero]
  have k := b.J.cut_tendsto x
  rw [e] at k
  exact tendsto_nhds_unique k tendsto_const_nhds

theorem null_iff (b : Base T) {s : Set ℝ} (m : MeasurableSet s) (x : T.H) :
    marginal b x s = 0 ↔ proj b s x = 0 := by
  refine ⟨proj_zero b m,fun h => ?_⟩
  letI := finite b x
  have e := window_norm b s m x
  simp only [h,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at e
  exact (ENNReal.toReal_eq_zero_iff _).mp e.symm |>.resolve_right (measure_ne_top _ _)

theorem same_null (b : Base T) (x : T.H) {s : Set ℝ} (m : MeasurableSet s) :
    marginal b (b.J.buffer x) s = 0 ↔ marginal b x s = 0 := by
  rw [null_iff b m,null_iff b m,proj,← ContinuousLinearMap.mul_apply,
    commute_buffer b (window_bounded m),ContinuousLinearMap.mul_apply,buffer_zero]

#print axioms GoT.Realization.commute_buffer
#print axioms GoT.Realization.buffer_zero
#print axioms GoT.Realization.null_iff
#print axioms GoT.Realization.same_null
end GoT.Realization
