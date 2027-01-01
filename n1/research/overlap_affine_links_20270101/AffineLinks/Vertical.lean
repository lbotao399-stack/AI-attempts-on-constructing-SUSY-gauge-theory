import AffineLinks.Metric

/-! Consecutive normalized links including the last third of an edge. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open WilsonCompare IndexTransport
namespace AffineLinks

variable (u v : SU2) (t s : ℝ)

theorem linear_step :
    ‖segment u v t - segment u v s‖ = |t-s| * gap u v := by
  have e : segment u v t - segment u v s = (t-s) • (fundamental v - fundamental u) := by
    unfold segment blend
    module
  rw [e,norm_smul,Real.norm_eq_abs,norm_sub_rev,gap]

theorem step_cost (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1) (d : gap u v ≤ 1) :
    gap (point u v t) (point u v s) ≤ |t-s| * gap u v + (gap u v)^2/2 := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (segment u v t) _).trans
  apply (add_le_add (quadratic_cost u v t ht d)
    (norm_sub_le_norm_sub_add_norm_sub _ (segment u v s) _)).trans
  rw [linear_step,norm_sub_rev (segment u v s)]
  linarith [quadratic_cost u v s hs d]

theorem third (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (a : s-t = 1/3) (d : gap u v ≤ 1) :
    gap (point u v t) (point u v s) ≤ gap u v / 3 + (gap u v)^2/2 := by
  have k := step_cost u v t s ht hs d
  rw [abs_sub_comm,a,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3)] at k
  linarith

end AffineLinks

#print axioms AffineLinks.linear_step
#print axioms AffineLinks.step_cost
#print axioms AffineLinks.third
