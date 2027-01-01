import ChargeLimit.GLChart

/-! A single integrable majorant for both sides of the moving momentum split. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
open Annulus (radial coord region)
variable {C D : ℝ} {P Q : Base → ℝ} {p : Base} {x y : Space}

def majorNorm (r : ℝ) := if r ≤ 1 then 1/r^3 else 1/r^5
def major (x : Space) := majorNorm ‖x‖

lemma major_nn (x : Space) : 0 ≤ major x := by
  unfold major majorNorm
  split <;> positivity

lemma major_inside (hx : ‖x‖ ≤ 1) : major x = 1/‖x‖^3 := if_pos hx

lemma major_outside (hx : 1 ≤ ‖x‖) : major x = 1/‖x‖^5 := by
  rcases hx.eq_or_lt with h|h
  · simp [major,majorNorm,← h]
  exact if_neg h.not_ge

lemma major_int : Integrable major := by
  unfold major
  rw [integrable_fun_norm_addHaar,Annulus.finrank]
  change IntegrableOn (fun r => r^3 • majorNorm r) (Ioi 0)
  rw [show Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 by ext r; simp]
  apply IntegrableOn.union
  · have hc : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 1) :=
      integrableOn_const (by simp)
    refine hc.congr_fun (fun r hr => ?_) measurableSet_Ioc
    rw [smul_eq_mul,majorNorm,if_pos hr.2]
    have h := hr.1.ne'
    field_simp
  have hi := integrableOn_Ioi_rpow_of_lt (a:=(-2:ℝ)) (by norm_num) (c:=1) zero_lt_one
  refine hi.congr_fun (fun r hr => ?_) measurableSet_Ioi
  have h : 1 < r := hr
  have hp := zero_lt_one.trans h
  change r ^ (-(2:ℝ)) = r^3 • majorNorm r
  rw [Real.rpow_neg hp.le,Real.rpow_two,smul_eq_mul,majorNorm,if_neg h.not_ge]
  field_simp

end ChargeLimit.VectorLoop
