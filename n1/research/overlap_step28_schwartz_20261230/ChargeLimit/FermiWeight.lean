import ChargeLimit.FermiGeometric
import ChargeLimit.FermiPhase

/-! A pointwise lower bound for the physical squared singular value at every antiperiodic frequency. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Propagator

open Matrix
open Dispersion (Phase Momentum Unitary Anti wave angle phase scalar symbol Joint)
variable {N : ℕ+} {cut : Lattice N} {k l : Lattice N} {z : Phase} {i : Fin 4}

def eigen (k : Lattice N) := scalar (frequency k) / 2

lemma length (k : Lattice N) :
    Dispersion.lengthSq (momentum k) =
      ((N.val:ℝ)⁻¹ * Real.pi)^2 * ∑ i, level (k i)^2 := by
  rw [Dispersion.lengthSq,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [momentum_eq,mul_pow]

lemma gap (k : Lattice N) : 4*box k ≤ 9*(N.val:ℝ)^2 * eigen k := by
  have hn : 0 < (N.val:ℝ) := by exact_mod_cast N.pos
  have hp := Dispersion.principal (p:=momentum k) fun i =>
    abs_le.mpr ⟨(zone k i).1.le,(zone k i).2⟩
  rw [length] at hp
  apply (box_bound k).trans
  rw [eigen,frequency]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hp (show (0:ℝ) ≤ 2 by norm_num))
    (by positivity : 0 ≤ 9*(N.val:ℝ)^2))
  have hpi := Real.pi_pos
  exact le_of_eq (by field_simp)

lemma eigen_pos (k : Lattice N) : 0 < eigen k :=
  pos_of_mul_pos_right ((mul_pos (by norm_num) (box_pos k)).trans_le (gap k)) (by positivity)

lemma inverse_bound (k : Lattice N) :
    (eigen k)⁻¹ ≤ 9/4 * (N.val:ℝ)^2 * (box k)⁻¹ := by
  rw [inv_le_iff_one_le_mul₀ (eigen_pos _),mul_right_comm _ (box k)⁻¹,
    ← div_eq_mul_inv,le_div_iff₀ (box_pos _)]
  linarith only [gap k]

end ChargeLimit.Propagator
