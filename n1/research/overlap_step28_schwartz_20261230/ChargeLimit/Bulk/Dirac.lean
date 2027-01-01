import ChargeLimit.Bulk.Sign
import ChargeLimit.PressurePartition

/-! The complex overlap has bounded operator norm on the enlarged region, including configurations with a singular overlap. -/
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

lemma dirac_norm (h : ‖H - Relative.core cut‖ ≤ 1/1024) : ‖Relative.dirac H‖ ≤ 545 := by
  obtain ⟨hu,hs⟩ := slack_bound h
  have hn : ‖polarity H‖ ≤ 1088 := by
    rw [polarity]
    refine (norm_mul_le _ _).trans ?_
    rw [Tail.scaled (by norm_num)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 1/16))
      (series_norm hs) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  rw [Relative.dirac,Tail.scaled (by norm_num)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add le_rfl (norm_mul_le _ _))) (by norm_num : (0:ℝ) ≤ 1/2)).trans ?_
  rw [CStarRing.norm_of_mem_unitary (Tail.chir_unit N),norm_one,one_mul]
  linarith only [hn]

lemma det_size (h : ‖H‖ ≤ 545) : ‖H.det‖ ≤ ((545:ℝ)^12)^(N.val^4) := by
  have hh := Minor.det_bound (show ‖(545:ℂ)⁻¹ • H‖ ≤ 1 by
    rw [norm_smul,norm_inv,Complex.norm_ofNat,inv_mul_le_iff₀ (by norm_num),mul_one]
    exact h)
  rw [det_smul,norm_mul,norm_pow,norm_inv,Complex.norm_ofNat,inv_pow,
    inv_mul_le_iff₀ (by positivity),mul_one] at hh
  have hd : Fintype.card (Component N) = 12 * N.val^4 := by
    exact_mod_cast Pressure.dimension N
  rwa [hd,pow_mul] at hh

end ChargeLimit.Bulk
