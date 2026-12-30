import ScaleTests

/-! The maximum residual phase is θ/2 after centering. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.SU YM.CF.Lat YM.CF.BZ
open Actual1655.Physical Actual1655.Transport Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator Kronecker
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux

variable {I : Type} [Fintype I] [DecidableEq I]
variable (θ : ℝ) (hp : 0 < θ) (hu : θ ≤ 16/1000)

theorem angle_defect (E : Op I) (h : ‖E‖ ≤ θ/2) :
    star E * E ≤ (θ^2/4) • (1:Op I) := by
  have s := IsSelfAdjoint.of_nonneg (star_mul_self_nonneg E)
  have hn : ‖-(star E * E)‖ ≤ (θ^2/4) := by
    rw [norm_neg]
    apply (norm_mul_le _ _).trans
    rw [norm_star]
    exact (mul_self_le_mul_self (norm_nonneg _) h).trans (by linarith)
  exact neg_le_neg_iff.mp (op_ge_neg_scalar s.neg hn)

include hp hu in
theorem angle_direction (W W' : WilsonFrame I) (i : Axis)
    (small : ‖W.T i - W'.T i‖ ≤ θ/2) :
    (9/10:ℝ) • W.lap i - (18/1000*θ) • (1:Op I) ≤ W'.lap i := by
  have err := smul_le_smul_of_nonneg_left (angle_defect θ _ small)
    (by norm_num : (0:ℝ) ≤ 9/2)
  rw [smul_smul] at err
  have err' := err.trans (smul_le_smul_of_nonneg_right
    (by nlinarith : (9/2:ℝ) * (θ^2/4) ≤ 18/1000*θ) (zero_le_one : (0:Op I) ≤ 1))
  have y := smul_le_smul_of_nonneg_left (shift_young (1 - W.T i) (W.T i - W'.T i))
    (by norm_num : (0:ℝ) ≤ 1/2)
  rw [sub_add_sub_cancel] at y
  rw [W'.lap_factor,W.lap_factor]
  apply le_trans (sub_le_sub_left err' _)
  exact le_trans (le_of_eq (by module)) y

include hp hu in
theorem angle_laplacian (W W' : WilsonFrame I)
    (small : ∀ i, ‖W.T i - W'.T i‖ ≤ θ/2) :
    (9/10:ℝ) • scalarLap W - (72/1000*θ) • (1:Op I) ≤ scalarLap W' := by
  have y := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => angle_direction θ hp hu W W' i (small i))
  rw [scalarLap,scalarLap,← scalarLap_formula,← scalarLap_formula]
  apply le_trans _ y
  simp only [Fin.sum_univ_four]
  exact le_of_eq (by module)


theorem move_scale_test (W W' : WilsonFrame I) (u : I → ℂ)
    (s : ScaleTest θ W u) (C : Op I) (hc : C ∈ unitary (Op I))
    (hop : ∀ i, C * W.T i = W'.T i * C)
    (spin : spinSelector W' * C = C * spinSelector W) :
    ScaleTest θ W' (C *ᵥ u) := by
  intro w orth
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec] at orth
  have b := s (star C *ᵥ w) orth
  rw [← tested_one,move_tested C hc 1 1 (by rw [mul_one,one_mul]),tested_one,
    move_tested C hc _ _ (move_laplacian W W' C hc hop),
    move_tested C hc _ _ spin.symm] at b
  exact b



include hp hu in
theorem shift_scale_test (W W' : WilsonFrame I) (u : I → ℂ)
    (s : ScaleTest θ W u) (same : spinSelector W = spinSelector W')
    (small : ∀ i, ‖W.T i - W'.T i‖ ≤ θ/2) :
    ShiftTest θ W' u := by
  intro w hw
  have b := tested_mono (angle_laplacian θ hp hu W W' small) w
  rw [tested_sub,tested_smul,tested_smul,tested_one] at b
  obtain ⟨lo,hi⟩ := s w hw
  rw [same] at hi
  constructor <;> linarith

#print axioms angle_defect
#print axioms angle_direction
#print axioms angle_laplacian
#print axioms move_scale_test
#print axioms shift_scale_test
end Actual1655.EvenFlux
