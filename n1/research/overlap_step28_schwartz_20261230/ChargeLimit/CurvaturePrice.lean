import ChargeLimit.JacobiTest
import ChargeLimit.CurvaturePhysical
import ChargeLimit.ScalarMinor

/-! At a nonsingular background a single price works for all orders.
Its square is the reciprocal of the guaranteed spectral gap. -/
noncomputable section
open Paper Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace ChargeLimit.Curvature
open MassBound (factor weight)
open ScalarMass (matrix source quad)
variable {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
  {N : ℕ+} {t r : ℝ}

lemma price (hr : 0 ≤ r) : ∃ t ∈ Set.Ioc (0:ℝ) 1,
    (t⁻¹)^2 = Real.sqrt (1+r) ∧ (t^2)^2 * (1+r) = 1 := by
  have hh : 0 < 1+r := by linarith
  have hn := Real.sqrt_pos.mpr hh
  have hl : 1 ≤ Real.sqrt (1+r) := Real.one_le_sqrt.mpr (by linarith)
  let s := (Real.sqrt (1+r))⁻¹
  have hs : 0 < s := inv_pos.mpr hn
  have he := Real.sq_sqrt hs.le
  refine ⟨Real.sqrt s,⟨Real.sqrt_pos.mpr hs,Real.sqrt_le_iff.mpr ⟨zero_le_one,?_⟩⟩,?_,?_⟩
  · simpa only [one_pow] using inv_le_one_of_one_le₀ hl
  · rw [inv_pow,he,show s = (Real.sqrt (1+r))⁻¹ from rfl,inv_inv]
  rw [he,show s = (Real.sqrt (1+r))⁻¹ from rfl,inv_pow,Real.sq_sqrt hh.le,
    inv_mul_cancel₀ hh.ne']

variable {cut : Lattice N} {V : GaugeField N} {Y : Grassmann N} {b : ℝ} {j : ℕ}

theorem controlled (cut : Lattice N) (h : Paper.Regular V) (hp : (source cut V).coeff 0 ≠ 0)
    (hg : 0 < ‖gluinoIntegral cut V 0 0‖) (hy : ScalarMass.Priced j Y b) :
    ‖Minor.value (matrix cut V) Y‖ ≤
      ‖gluinoIntegral cut V 0 0‖ * (Real.sqrt (1+rate (source cut V)) ^ j * b) := by
  obtain ⟨hz,_,hv⟩ := physical cut h hp
  obtain ⟨s,hs,he,hsq⟩ := price hz
  have hu : IsUnit (matrix cut V).det := isUnit_iff_ne_zero.mpr (norm_pos_iff.mp (by
    rw [determinant _ h]
    exact pow_pos hg 2))
  have hl (i) : (s^2)^2 ≤ modes (matrix cut V) i := by
    apply le_of_mul_le_mul_right _ (show 0 < 1 + rate (source cut V) by linarith)
    rw [hsq,mul_comm]
    exact (hv i).2
  obtain ⟨R,hr,hrg⟩ := right_inverse hu hl
  obtain ⟨ha,ha'⟩ := Minor.massless_bound cut V h
  have ht := Jacobi.test hs.1 hs.2 ha ha' hg.le (determinant cut h).le hr hrg
  have hb := ((hy s hs).along ht).bound
  rwa [one_mul,he] at hb

end ChargeLimit.Curvature
