import XuGap.BallReduce
import XuGap.CompactProduct

/-!
# Time smearing of an arbitrary bounded observable in weak form
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D}

/-- The input is a strongly continuous translates family. The time
derivative is required only between two core vectors. -/
structure ObservationOrbit (N : Module.End ℂ D) where
  U : ℝ → H →L[ℂ] H
  continuous : ∀ x, Continuous (fun t => U t x)
  unit : ∀ t, ‖U t‖ ≤ 1
  dif : ∀ x y : D, ∀ t, HasDerivAt (fun u => ⟪(x : H),U u y⟫_ℂ)
    (Complex.I * (⟪(N x : H),U t y⟫_ℂ - ⟪(x : H),U t (N y)⟫_ℂ)) t

variable (a : ObservationOrbit N)

def ObservationOrbit.average (f : TimeTest) (y : H) : H :=
  ∫ t, f t • a.U t y

theorem ObservationOrbit.cost (t : ℝ) (y : H) : ‖a.U t y‖ ≤ ‖y‖ :=
  ((a.U t).le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg _) (a.unit t))

theorem ObservationOrbit.integrable (f : TimeTest) (y : H) :
    Integrable fun t => f t • a.U t y := by
  refine (f.integrable.norm.mul_const ‖y‖).mono'
    (f.continuous.smul (a.continuous y)).aestronglyMeasurable ?_
  filter_upwards with t
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (a.cost _ _) (norm_nonneg _)

theorem ObservationOrbit.bound (f : TimeTest) (y : H) :
    ‖a.average f y‖ ≤ (∫ t, ‖f t‖) * ‖y‖ := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (f.integrable.norm.mul_const ‖y‖) ?_
  filter_upwards with t
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (a.cost _ _) (norm_nonneg _)

def ObservationOrbit.linear (f : TimeTest) : H →ₗ[ℂ] H where
  toFun := a.average f
  map_add' x y := by
    simp only [ObservationOrbit.average,map_add,smul_add]
    exact integral_add (a.integrable f x) (a.integrable f y)
  map_smul' c x := by
    simp only [ObservationOrbit.average,map_smul,RingHom.id_apply,smul_comm _ c]
    rw [integral_smul]

variable [CompleteSpace H]

theorem ObservationOrbit.weak (f : TimeTest) (x y : H) :
    ⟪x,a.average f y⟫_ℂ = ∫ t, f t * ⟪x,a.U t y⟫_ℂ := by
  rw [average,← integral_inner (a.integrable f y)]
  simp_rw [inner_smul_right]

omit [CompleteSpace H] in
theorem ObservationOrbit.scalar_int (f : TimeTest) (x y : H) :
    Integrable (fun t => f t * ⟪x,a.U t y⟫_ℂ) := by
  simp_rw [mul_comm (f _) _]
  apply f.integrable.bdd_mul (continuous_const.inner (a.continuous y)).aestronglyMeasurable
  exact ⟨‖x‖*‖y‖,fun t => (norm_inner_le_norm x _).trans
    (mul_le_mul_of_nonneg_left (a.cost t y) (norm_nonneg _))⟩

#print axioms XuGap.ObservationOrbit.cost
#print axioms XuGap.ObservationOrbit.integrable
#print axioms XuGap.ObservationOrbit.bound
#print axioms XuGap.ObservationOrbit.weak
#print axioms XuGap.ObservationOrbit.scalar_int

end XuGap
