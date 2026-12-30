import Regularity.Bump

/-!
# Local synthesis of arbitrary fiber values under the magnetic seam
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)


theorem slot_finite (a : Vec) (v : Fiber) (x : Vec) :
    Summable (fun k => slot a v k x) := by
  by_cases h : ∃ k, dist (shiftVec (-k) x) a < 1/2
  · obtain ⟨k,h⟩ := h
    apply summable_of_ne_finset_zero (s:={k})
    intro l hl
    have ne : l ≠ k := by simpa only [Finset.mem_singleton] using hl
    have b : ¬dist (shiftVec (-l) x) a < 1/2 := fun u => ne (nearby u h)
    exact slot_zero v (by linarith)
  · push_neg at h
    apply summable_of_ne_finset_zero (s:=∅)
    exact fun l _ => slot_zero v ((by norm_num : (1:ℝ)/4 ≤ 1/2).trans (h l))

theorem probe_move (a : Vec) (v : Fiber) (k : Shift) (x : Vec) :
    probe a v (shiftVec k x) = fiberAct (twistRead k x) (probe a v x) := by
  unfold probe
  rw [←(Equiv.addLeft k).tsum_eq (fun i => slot a v i (shiftVec k x))]
  have e := ((fiberAct (twistRead k x)).toContinuousLinearMap.hasSum (slot_finite a v x).hasSum)
  simpa only [Equiv.coe_addLeft,slot_move] using e.tsum_eq

theorem probe_smooth (a : Vec) (v : Fiber) : ContDiff ℝ ∞ (probe a v) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : ∃ k, dist (shiftVec (-k) x) a < 1/2
  · obtain ⟨k,h⟩ := h
    refine (slot_smooth a v k).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [((shifted (-k)).continuous.dist continuous_const).continuousAt.eventually
      (gt_mem_nhds h)] with y g
    exact probe_eval v g
  · push_neg at h
    refine (contDiffAt_const (c:=(0:Fiber))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0:ℝ)<1/4)] with y hy
    rw [probe]
    have z (k : Shift) : slot a v k y = 0 := by
      apply slot_zero
      have t := dist_triangle (shiftVec (-k) x) (shiftVec (-k) y) a
      rw [shift_dist,dist_comm x] at t
      linarith only [t,h k,Metric.mem_ball.mp hy]
    simp only [z,tsum_zero]

theorem probe_test (a : Vec) (v : Fiber) : Test (probe a v) := by
  refine ⟨probe_smooth a v,fun x i => ?_⟩
  rw [←shift_axis,probe_move]

theorem probe_near {a x : Vec} (v : Fiber) (h : dist x a < 1/8) : probe a v x = v := by
  have b : dist (shiftVec (-(0:Shift)) x) a < 1/2 := by
    rw [neg_zero,shift_zero]
    linarith
  rw [probe_eval v b,slot,neg_zero,shift_zero,twist_zero,fiber_one,
    (bump a).one_of_mem_closedBall (Metric.mem_closedBall.mpr h.le),one_smul]

#print axioms XuGap.MagneticGrid.Regularity.slot_finite
#print axioms XuGap.MagneticGrid.Regularity.probe_move
#print axioms XuGap.MagneticGrid.Regularity.probe_smooth
#print axioms XuGap.MagneticGrid.Regularity.probe_test
#print axioms XuGap.MagneticGrid.Regularity.probe_near

end XuGap.MagneticGrid.Regularity
