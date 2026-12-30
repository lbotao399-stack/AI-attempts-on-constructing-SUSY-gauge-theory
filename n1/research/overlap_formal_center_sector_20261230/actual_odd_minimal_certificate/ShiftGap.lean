import PlaneTransfer

/-! Stability of the sparse scalar test under a centered offset.
The small shift distance is an input. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux
variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
theorem shift_young (X E : Op I) :
    (9/10:ℝ) • (star X * X) - (9:ℝ) • (star E * E) ≤ star (X+E) * (X+E) := by
  rw [← sub_nonneg]
  apply le_trans (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/10)
    (star_mul_self_nonneg (X + (10:ℝ) • E)))
  apply le_of_eq
  simp only [star_add,star_smul,star_trivial,add_mul,mul_add,
    Matrix.smul_mul,Matrix.mul_smul]
  module

theorem shift_defect (E : Op I) (h : ‖E‖ ≤ 8/1000) :
    star E * E ≤ (64/1000000:ℝ) • (1:Op I) := by
  have s := IsSelfAdjoint.of_nonneg (star_mul_self_nonneg E)
  have hn : ‖-(star E * E)‖ ≤ (64/1000000:ℝ) := by
    rw [norm_neg]
    apply (norm_mul_le _ _).trans
    rw [norm_star]
    exact (mul_self_le_mul_self (norm_nonneg _) h).trans (by norm_num)
  exact neg_le_neg_iff.mp (op_ge_neg_scalar s.neg hn)

theorem direction_lower (W W' : WilsonFrame I) (i : Axis)
    (small : ‖W.T i - W'.T i‖ ≤ 8/1000) :
    (9/10:ℝ) • W.lap i - (3/10000:ℝ) • (1:Op I) ≤ W'.lap i := by
  have err := smul_le_smul_of_nonneg_left (shift_defect _ small)
    (by norm_num : (0:ℝ) ≤ 9/2)
  rw [smul_smul] at err
  have err' := err.trans (smul_le_smul_of_nonneg_right
    (by norm_num : (9/2:ℝ) * (64/1000000) ≤ 3/10000) (zero_le_one : (0:Op I) ≤ 1))
  have y := smul_le_smul_of_nonneg_left (shift_young (1 - W.T i) (W.T i - W'.T i))
    (by norm_num : (0:ℝ) ≤ 1/2)
  rw [sub_add_sub_cancel] at y
  rw [W'.lap_factor,W.lap_factor]
  apply le_trans (sub_le_sub_left err' _)
  exact le_trans (le_of_eq (by module)) y

theorem shift_laplacian (W W' : WilsonFrame I)
    (small : ∀ i, ‖W.T i - W'.T i‖ ≤ 8/1000) :
    (9/10:ℝ) • scalarLap W - (12/10000:ℝ) • (1:Op I) ≤ scalarLap W' := by
  have y := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => direction_lower W W' i (small i))
  rw [scalarLap,scalarLap,← scalarLap_formula,← scalarLap_formula]
  apply le_trans _ y
  simp only [Fin.sum_univ_four]
  exact le_of_eq (by module)

theorem shift_scalar_test (W W' : WilsonFrame I) (u : I → ℂ)
    (s : ScalarTest W u) (same : spinSelector W = spinSelector W')
    (small : ∀ i, ‖W.T i - W'.T i‖ ≤ 8/1000) :
    ∀ w, star u ⬝ᵥ w = 0 →
      (1284/100000:ℝ) * (star w ⬝ᵥ w).re ≤ tested (scalarLap W') w ∧
      (2634/100000:ℝ) * (star w ⬝ᵥ w).re - (135/10000:ℝ) * tested (spinSelector W') w ≤
        tested (scalarLap W') w := by
  intro w hw
  have b := tested_mono (shift_laplacian W W' small) w
  rw [tested_sub,tested_smul,tested_smul,tested_one] at b
  obtain ⟨lo,hi⟩ := s w hw
  rw [same] at hi
  constructor <;> linarith

#print axioms shift_young
#print axioms shift_defect
#print axioms direction_lower
#print axioms shift_laplacian
#print axioms shift_scalar_test
end Actual1655.EvenFlux
