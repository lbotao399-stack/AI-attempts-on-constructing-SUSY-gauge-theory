import ChargeLimit.FSRemove
import ChargeLimit.FSInteriorLimit

/-! The complementary integral in period units with exact support, normalization and Jacobian. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FiniteScreen

open Annulus (axis index cell boxes lead)
open Screening (mesh mesh_pos)
open Propagator (label momentum)
open VectorLoop (unitDir)
open Infrared (curve rad ratio omega)
variable {i j : Fin 4} {r s t h C D : ℝ} {x y u v : Space}
variable {N : ℕ+} {k : Lattice N}

lemma edge_eq (n : 4 ≤ N.val) (i j : Fin 4) (x : Space) :
    (N.val:ℝ)^4 * (tail i j ((N.val:ℝ) • x) - core N i j ((N.val:ℝ) • x)) =
      edge i j x := by
  have hp := period_pos N
  have hn : (4:ℝ) ≤ N.val := by exact_mod_cast n
  have hh : ‖(N.val:ℝ) • x‖ ≤ (N.val:ℝ)/4 ↔ ‖x‖ ≤ 1/4 := by
    rw [VectorLoop.dilated_norm hp,show (N.val:ℝ)/4 = (N.val:ℝ)*(1/4) by ring,
      mul_le_mul_iff_right₀ hp]
  by_cases hx : ‖x‖ ≤ 1/4
  · simp only [edge,if_neg hx.not_gt,tail,core,Set.indicator,Annulus.mem,hh,hx,
      and_true,sub_self,mul_zero]
  have h₁ := lt_of_not_ge (mt hh.mp hx)
  have h₂ : 1 ≤ ‖(N.val:ℝ) • x‖ := by linarith
  simp only [edge,if_pos (not_le.mp hx),tail,if_pos h₂,core,Set.indicator,Annulus.mem,
    hh,hx,and_false,if_false,sub_zero]
  exact (Annulus.homogeneous i j x hp).symm

lemma high_eq (n : 4 ≤ N.val) (i j : Fin 4) :
    high N i j = VectorLoop.scaled N.val (pack N i j) := by
  funext x
  rw [high,VectorLoop.scaled,pack]
  by_cases hx : (N.val:ℝ) • x ∈ boxes N
  · rw [if_pos hx,Set.indicator_of_mem hx,snap,hard_scaled,add_sub_assoc,mul_add,edge_eq n]
  rw [if_neg hx,Set.indicator_of_notMem hx,core_zero n i j hx,sub_zero,mul_zero]

lemma high_int (n : 4 ≤ N.val) (i j : Fin 4) : Integrable (high N i j) := by
  rw [high_eq n]
  exact VectorLoop.scaled_int (pack_int _ _ _) (period_pos _)

lemma high_integral (n : 4 ≤ N.val) (i j : Fin 4) :
    (∫ x, high N i j x) = ∫ x, pack N i j x := by
  rw [high_eq n,VectorLoop.scaled_integral (period_pos _)]

end ChargeLimit.FiniteScreen
