import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace XuGap
noncomputable section
open Set Filter Function
variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
/-- November (9.12), applied to the actual mean-zero frame map x−F(x,A)
with F scaled by p0/2. No independent minimizer is assumed. The
quarter map and quarter displacement are the original contraction margins. -/
theorem actualOriginalFramePicardBall (T : E → E) (r : ℝ)
    (hr : 0 ≤ r) (h0 : ‖T 0‖ ≤ r/4)
    (hLip : ∀ x y : E, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖T x-T y‖ ≤ (1/4:ℝ)*‖x-y‖) :
    ∃ x : E, ‖x‖ ≤ r/3 ∧ T x=x ∧
      (∀ y : E, ‖y‖ ≤ r → T y=y → y=x) ∧
      Tendsto (fun n : ℕ => (T^[n]) 0) atTop (nhds x) := by
  let S := Metric.closedBall (0:E) r
  have hmem (y:E) : y ∈ S ↔ ‖y‖≤r := by simp [S, dist_zero_right]
  have hS : MapsTo T S S := by
    intro x hx
    apply (hmem (T x)).2
    have h := hLip x 0 (hmem x |>.1 hx) (by simpa using hr)
    rw [sub_zero] at h
    have ht:=norm_add_le (T x-T 0) (T 0)
    rw [sub_add_cancel] at ht
    linarith only [hr,h0,h,ht,(hmem x).1 hx]
  have hC : ContractingWith (1/4:NNReal) (hS.restrict T S S) := by
    refine ⟨by rw [one_div]; exact inv_lt_one_of_one_lt₀ (by norm_num), LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (T x.val) (T y.val) ≤ ((1/4:NNReal):ℝ)*dist x.val y.val
    simpa only [dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using
      hLip x.val y.val ((hmem x.val).1 x.property) ((hmem y.val).1 y.property)
  have hzero : (0:E) ∈ S := (hmem 0).2 (by simpa using hr)
  obtain ⟨x,hx,hfix,hlim,_⟩ := hC.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hS hzero (edist_ne_top _ _)
  have hxR:‖x‖≤r := (hmem x).1 hx
  have hfast:= hLip x 0 hxR (by simpa using hr)
  have hFixNorm : ‖x‖≤r/3 := by
    rw [hfix.eq,sub_zero] at hfast
    have hh:= norm_add_le (x-T 0) (T 0)
    rw [sub_add_cancel] at hh
    linarith only [hfast,hh,h0]
  refine ⟨x,hFixNorm,hfix.eq,?_,hlim⟩
  intro y hy hyfix
  have h := hLip y x hy hxR
  rw [hyfix,hfix.eq] at h
  have hn:‖y-x‖=0 := le_antisymm (by linarith only [h]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)
#print axioms actualOriginalFramePicardBall
end
end XuGap
