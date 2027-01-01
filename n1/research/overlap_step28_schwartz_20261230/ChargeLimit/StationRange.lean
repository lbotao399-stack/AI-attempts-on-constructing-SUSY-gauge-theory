import ChargeLimit.StationMatrix

/-! An exponentially local Hessian of the stationary value even at nonzero small backgrounds. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

variable {V : Field N}

def scale := count 1 * L.C
lemma scale_pos : 0 < L.scale := mul_pos (count_pos _) L.C_pos

lemma chain (hs : |s| ≤ L.radius) (hv : ‖V‖ < L.margin) (Y : Field N) :
    matrixOf (L.value s) V Y = matrixOf (action c s) (L.actual s V)
      (L.response hs (L.actual_le hs hv.le) Y) := by
  funext i
  rw [entry_eq,entry_eq,hessian,(L.envelope_second hs hv).fderiv]
  rfl

theorem value_row (hs : |s| ≤ L.radius) (hv : ‖V‖ < L.margin) (i : Index N) :
    massRow (matrixOf (L.value s) V) i ≤ L.scale * (1+L.K) := by
  apply row_le (mul_nonneg L.scale_pos.le (add_nonneg zero_le_one L.K_pos.le))
  intro Y
  rw [L.chain hs hv,mul_assoc]
  exact (L.matrix_norm hs (L.actual_le hs hv.le) _).trans
    (mul_le_mul_of_nonneg_left (L.response_bound hs _ _) L.scale_pos.le)

lemma value_tail (hs : |s| ≤ L.radius) (hv : ‖V‖ < L.margin) (i : Index N) (n : ℕ) :
    farRow (matrixOf (L.value s) V) i (n+2) ≤ L.scale * (L.gain n * L.K) := by
  have hp := mul_nonneg (L.gain_pos n).le L.K_pos.le
  apply far_le (mul_nonneg L.scale_pos.le hp)
  intro F hF
  have hx := L.actual_le hs hv.le
  let T := L.response hs hx F
  let Z : Field N := fun j => if Near 1 i j then T j else 0
  have hm : ‖Z‖ ≤ L.gain n * L.K * ‖F‖ := by
    have hh := mul_nonneg hp (norm_nonneg F)
    refine (pi_norm_le_iff_of_nonneg hh).mpr fun j => ?_
    unfold Z
    split
    · next hj =>
      rw [Real.norm_eq_abs]
      exact L.exterior hs hx (fun k hk => hF k ((hj.add hk).mono (by omega)))
    rw [norm_zero]
    exact hh
  have he := matrix_near (Y:=T) (Z:=Z) (i:=i) (L.ready hs hx)
    (fun j hj => (if_pos hj).symm)
  rw [L.chain hs hv,he,← Real.norm_eq_abs,mul_assoc]
  exact (norm_le_pi_norm _ i).trans ((L.matrix_norm hs hx Z).trans
    (mul_le_mul_of_nonneg_left hm L.scale_pos.le))

theorem value_exp :
    ∃ D q : ℝ, 0 < D ∧ 0 < q ∧ q < 1 ∧ ∀ (N : ℕ+) (s : ℝ) (V : Field N),
      |s| ≤ L.radius → ‖V‖ < L.margin → ∀ (i : Index N) (n : ℕ),
      farRow (matrixOf (L.value s) V) i (n+2) ≤ D * q^n := by
  obtain ⟨D,hD,h⟩ := L.exponential
  refine ⟨L.scale * (D*L.K),L.decay,mul_pos L.scale_pos (mul_pos hD L.K_pos),
    L.decay_pos,L.decay_lt,?_⟩
  intro N s V hs hv i n
  apply (L.value_tail hs hv i n).trans
  rw [mul_assoc L.scale (D*L.K),mul_right_comm D]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h n) L.K_pos.le) L.scale_pos.le

end Bounds

end ChargeLimit.Chart
