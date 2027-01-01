import ChargeLimit.MinorPhysical
import ChargeLimit.IdealFlat

/-! Contraction of the physical massive operator and its mass times inverse, with exact antiperiodic cuts. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.FlatDet

open Matrix
open Propagator (green flat Clean)
variable {n : Type} [Fintype n] [DecidableEq n] {A B E F U : Matrix n n ℂ}
  {x y t a b m : ℝ} {N : ℕ+} {cut : Paper.Lattice N} {V : GaugeField N}

open scoped ComplexOrder

theorem massive_unit (cut : Paper.Lattice N) (hv : Paper.Regular V) (hm : 0 < m) (hl : m ≤ 1) :
    IsUnit (massive cut V m).det := by
  rw [← gluino_sq cut V hv]
  exact (isUnit_iff_ne_zero.mpr (gluino_pos cut V hv hm hl).ne').pow _

theorem contraction (cut : Paper.Lattice N) (hv : Paper.Regular V) (hm : 0 ≤ m) (hl : m ≤ 1) :
    ‖massive cut V m‖ ≤ 1 := by
  obtain ⟨W,hW,_,he⟩ := massive_form cut V hv m
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,norm_one,
    Minor.norm_of_unitary hW,abs_of_nonneg (by positivity),abs_of_nonneg (by linarith)]
  linarith

theorem mass_inverse (cut : Paper.Lattice N) (hv : Paper.Regular V) (hm : 0 ≤ m) (hl : m ≤ 1) :
    ‖m • (massive cut V m)⁻¹‖ ≤ 1 := by
  rcases hm.eq_or_lt with h|h
  · rw [← h,zero_smul,norm_zero]
    exact zero_le_one
  let X := (massive cut V m)⁻¹
  obtain ⟨W,hW,_,he⟩ := massive_form cut V hv m
  have ht : massive cut V m * X = 1 := Matrix.mul_nonsing_inv _ (massive_unit cut hv h hl)
  rw [he,Matrix.add_mul,smul_mul_assoc,smul_mul_assoc,Matrix.one_mul] at ht
  have he' := norm_sub_le (1 : FieldOp N) (((1-m)/2) • (W*X))
  rw [← eq_sub_of_add_eq ht,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (by positivity),abs_of_nonneg (by linarith),norm_one] at he'
  have hw := norm_mul_le W X
  rw [Minor.norm_of_unitary hW,one_mul] at hw
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hm]
  change m * ‖X‖ ≤ 1
  linarith only [he',mul_le_mul_of_nonneg_left hw (show 0 ≤ (1-m)/2 by linarith)]

end ChargeLimit.FlatDet
