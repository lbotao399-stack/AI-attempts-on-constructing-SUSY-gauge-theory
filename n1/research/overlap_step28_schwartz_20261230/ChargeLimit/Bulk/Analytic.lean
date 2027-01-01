import ChargeLimit.Bulk.Center

/-! A bounded holomorphic determinant on a volume-independent supremum ball. Zeros on the disk are allowed. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Matrix
open VectorLoop.FiniteDet (slot)
open VectorLoop.WindowBound (slot_bound)
open ComplexLink (Patch block)
open Chart.Coordinates (vector vector_bound)
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N} {z : ℂ}
  {P : Patch} {u r : ℝ} {F G H : FieldOp N}
open YM.CF
attribute [local instance] YM.CF.opCStarAlgebra

lemma diff_det : Differentiable ℂ (fun A : FieldOp N => A.det) := by
  simp_rw [Matrix.det_apply']
  fun_prop

lemma diff_at (h : ‖ComplexLink.wilson cut A z - Relative.core cut‖ ≤ 1/1024) :
    DifferentiableAt ℂ (bareDet cut A) z := by
  have hs := (slack_bound h).2.trans_lt Tail.rate_lt
  exact (diff_det _).comp z ((Relative.complex_dirac hs).comp z
    (ComplexLink.wilson_diff cut A z))

theorem analytic :
    ∃ r : ℝ, 0 < r ∧ ∀ {N : ℕ+} (cut : Lattice N) (A : Tree.Links N), ‖A‖ ≤ r →
      DiskJet.Region (bareDet cut A) 1 64 (((545:ℝ)^12)^count N) := by
  obtain ⟨d,hd,h⟩ := kernel
  refine ⟨d/64,by positivity,?_⟩
  intro N cut A ha
  refine ⟨zero_le_one,by norm_num,fun z hz => ?_⟩
  rw [one_mul] at hz
  have hk := h cut ((mul_le_mul_of_nonneg_right ha (norm_nonneg z)).trans_lt
    ((mul_lt_mul_of_pos_left hz (by positivity : 0 < d/64)).trans_eq (by ring)))
  exact ⟨diff_at hk,det_size (dirac_norm hk)⟩

end ChargeLimit.Bulk
