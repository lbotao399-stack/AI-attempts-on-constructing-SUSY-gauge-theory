import ChargeLimit.CurvatureInverse
import ChargeLimit.CurvatureRoots
import ChargeLimit.ScalarProduct

/-! The shift in the physical Pfaffian and the singular values of the
antiperiodic matrix are tied to the same real polynomial. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.Curvature
open MassBound (factor weight)
open ScalarMass (matrix source quad)
variable {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
  {N : ℕ+} {t r : ℝ}

variable {cut : Lattice N} {V : GaugeField N}

theorem product (cut : Lattice N) (h : Paper.Regular V) :
    (source cut V)^4 = ∏ i, quad (modes (matrix cut V) i) := by
  refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioi_infinite (0:ℝ)).mono ?_)
  intro x hx
  change Polynomial.eval x _ = Polynomial.eval x _
  rw [Polynomial.eval_pow,ScalarMass.source_eval cut h (show 0 < x from hx),Polynomial.eval_prod]
  exact ScalarMass.lift_product cut h hx (mass_product _ (ScalarMass.range (le_of_lt hx)))

theorem physical (cut : Lattice N) (h : Paper.Regular V) (hp : (source cut V).coeff 0 ≠ 0) :
    0 ≤ rate (source cut V) ∧
    4 * rate (source cut V) = ∑ i, excess (modes (matrix cut V) i) ∧
    ∀ i, 0 < modes (matrix cut V) i ∧
      1 ≤ (1 + rate (source cut V)) * modes (matrix cut V) i :=
  roots (nonneg _) (le_one (Minor.massless_bound cut V h).2) hp (product cut h)

lemma determinant (cut : Lattice N) (h : Paper.Regular V) :
    ‖(matrix cut V).det‖ = ‖gluinoIntegral cut V 0 0‖^2 := by
  have he := MassBound.physical_weight cut V h 0
  have hs : MassBound.gram 0 (matrix cut V) = (matrix cut V)ᴴ * matrix cut V := by
    simp only [MassBound.gram,zero_pow (by decide : 2 ≠ 0),zero_smul,sub_zero,one_smul,
      zero_add]
    rfl
  change ‖(MassBound.gram 0 (matrix cut V)).det‖ = _ at he
  rw [hs,Matrix.det_mul,Matrix.det_conjTranspose,norm_mul,norm_star] at he
  exact le_antisymm (le_of_sq_le_sq (by nlinarith only [he]) (sq_nonneg _))
    (le_of_sq_le_sq (by nlinarith only [he]) (norm_nonneg _))

end ChargeLimit.Curvature
