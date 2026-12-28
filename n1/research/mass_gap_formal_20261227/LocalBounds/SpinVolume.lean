import LocalBounds.SpinAction
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Minkowski form and volume of the spin action on test directions

Only the absolute value of the real determinant is needed to transport
compact tests. No invariance of a non-Euclidean norm is used.
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix MatrixGroups ComplexConjugate InnerProductSpace
namespace XuGap
open Spectral Compose
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5000

attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul

def Compose.spinMetric (x y : D2.V) : ℝ := ∑ i, x i * Hook.sg i * y i

theorem Compose.spin_metric_det (x : D2.V) :
    (pauli x).det = (spinMetric x x : ℂ) := by
  rw [pauli_det]
  apply congrArg Complex.ofReal
  simp [spinMetric,Fin.sum_univ_succ,Hook.sg]
  ring

theorem Compose.spin_metric_diag (h : SL2) (v : D2.V) :
    spinMetric (spinTest h v) (spinTest h v) = spinMetric v v := by
  apply Complex.ofReal_injective
  rw [← spin_metric_det,← spin_metric_det,pauli_test,det_mul,det_mul,det_conjTranspose,
    SpecialLinearGroup.det_coe,star_one,one_mul,mul_one]

theorem Compose.spin_metric_polar (x y : D2.V) :
    spinMetric (x+y) (x+y) = spinMetric x x + 2 * spinMetric x y + spinMetric y y := by
  simp only [spinMetric,Pi.add_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem Compose.spin_metric_invariant (h : SL2) (x y : D2.V) :
    spinMetric (spinTest h x) (spinTest h y) = spinMetric x y := by
  have e := spin_metric_diag h (x+y)
  rw [map_add,spin_metric_polar,spin_metric_polar x y,spin_metric_diag,spin_metric_diag] at e
  linarith

theorem Compose.spin_matrix_orthogonal (h : SL2) :
    (LinearMap.toMatrix' (spinTest h : D2.V →ₗ[ℝ] D2.V))ᵀ * Matrix.diagonal Hook.sg *
      LinearMap.toMatrix' (spinTest h : D2.V →ₗ[ℝ] D2.V) = Matrix.diagonal Hook.sg := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,LinearMap.toMatrix'_apply]
  have a (i : Fin 4) : (fun j : Fin 4 => if j = i then (1:ℝ) else 0) = Hook.e i := by
    funext j
    simp [Hook.e,Pi.single_apply]
  rw [a i,a j]
  change spinMetric (spinTest h (Hook.e i)) (spinTest h (Hook.e j)) = _
  rw [spin_metric_invariant]
  by_cases hij : i = j
  · subst j
    simp [spinMetric,Hook.e,Pi.single_apply]
  · simp [spinMetric,Hook.e,Pi.single_apply,hij,Ne.symm hij]

theorem Compose.spin_abs_det (h : SL2) :
    |LinearMap.det (spinTest h : D2.V →ₗ[ℝ] D2.V)| = 1 := by
  have hd : (Matrix.diagonal Hook.sg).det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by unfold Hook.sg; split <;> norm_num
  have d := congrArg Matrix.det (spin_matrix_orthogonal h)
  rw [det_mul,det_mul,det_transpose,LinearMap.det_toMatrix'] at d
  have sq : LinearMap.det (spinTest h : D2.V →ₗ[ℝ] D2.V) ^ 2 = 1 := by
    apply mul_right_cancel₀ hd
    rw [one_mul]
    refine Eq.trans ?_ d
    ring
  rcases sq_eq_one_iff.mp sq with h|h <;> simp [h]

theorem Compose.spin_volume (h : SL2) :
    MeasurePreserving (spinTest h) (volume : Measure D2.V) volume := by
  have ne : LinearMap.det (spinTest h : D2.V →ₗ[ℝ] D2.V) ≠ 0 :=
    abs_pos.mp ((spin_abs_det h).symm ▸ zero_lt_one)
  refine ⟨(spinTest h).continuous.measurable,?_⟩
  change Measure.map (spinTest h : D2.V →ₗ[ℝ] D2.V) volume = volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume ne,abs_inv,spin_abs_det,
    inv_one,ENNReal.ofReal_one,one_smul]

theorem Compose.spin_integral (h : SL2) (f : D2.V → ℝ) :
    (∫ x, f (spinTest h x)) = ∫ x, f x :=
  (spin_volume h).integral_comp' (f := (spinTest h).toHomeomorph.toMeasurableEquiv) f

#print axioms XuGap.Compose.spin_metric_det
#print axioms XuGap.Compose.spin_metric_diag
#print axioms XuGap.Compose.spin_metric_polar
#print axioms XuGap.Compose.spin_metric_invariant
#print axioms XuGap.Compose.spin_matrix_orthogonal
#print axioms XuGap.Compose.spin_abs_det
#print axioms XuGap.Compose.spin_volume
#print axioms XuGap.Compose.spin_integral
end XuGap
