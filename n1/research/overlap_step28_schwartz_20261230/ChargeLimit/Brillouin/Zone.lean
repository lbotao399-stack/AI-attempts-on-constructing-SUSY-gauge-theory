import ChargeLimit.Brillouin.Symbol

/-! A quadratic lower bound holds at every momentum in the principal cube. It controls the only logarithmic singularity. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brillouin

open Matrix
open Propagator (flat fourier eigen momentum)
open FlatDet (reference)
open Bulk (count)
variable {N : ℕ+} {cut : Paper.Lattice N} {k : Paper.Lattice N} {m r t x y : ℝ}
open Annulus (index cell boxes)
open FiniteScreen (closedCube center period_pos)
open Dispersion (phase scalar)
variable {p q : Space}

lemma angle_sq (p : Space) : Dispersion.lengthSq (angle p) = (2*Real.pi)^2 * ‖p‖^2 := by
  rw [Dispersion.lengthSq,← Annulus.squares,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_pow _ _ _

lemma quadratic (hp : p ∈ closedCube) : (4/9:ℝ)*‖p‖^2 ≤ symbol p := by
  have hh := Dispersion.principal (angle_zone hp)
  rw [angle_sq] at hh
  refine le_trans ?_ (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 2))
  have hpi := Real.pi_pos
  apply le_of_eq
  field_simp
  ring

lemma radius (hp : p ∈ closedCube) : ‖p‖ ≤ 1 := by
  have h : ‖p‖^2 ≤ ∑ _ : Fin 4, ((1:ℝ)/2)^2 := by
    rw [← Annulus.squares]
    exact Finset.sum_le_sum fun i _ => sq_le_sq.mpr
      (by rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]; exact hp i)
  norm_num at h
  nlinarith

lemma lower (hm : m ∈ Icc (0:ℝ) 1) (hp : p ∈ closedCube) :
    ‖p‖^2 / 3 ≤ value m p :=
  (by linarith only [quadratic hp,sq_nonneg ‖p‖] : ‖p‖^2 / 3 ≤ symbol p).trans
    (value_range hm _).1

lemma bound (hm : m ∈ Icc (0:ℝ) 1) (hp : p ∈ closedCube) (hn : 0 < ‖p‖) :
    |mode m p| ≤ 3 / ‖p‖^3 := by
  have hh : ‖p‖^3 / 3 ≤ value m p :=
    (div_le_div_of_nonneg_right (pow_le_pow_of_le_one hn.le (radius hp) (by decide : 2 ≤ 3))
      (by norm_num : (0:ℝ) ≤ 3)).trans (lower hm hp)
  have hu := (by positivity : 0 < ‖p‖^3/3).trans_le hh
  rw [mode,abs_of_nonpos (Real.log_nonpos hu.le (value_range hm _).2),← Real.log_inv]
  refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hu)).trans ((sub_le_self _ zero_le_one).trans ?_)
  rw [← inv_div]
  exact (inv_anti₀ (by positivity) hh)

end ChargeLimit.Brillouin
