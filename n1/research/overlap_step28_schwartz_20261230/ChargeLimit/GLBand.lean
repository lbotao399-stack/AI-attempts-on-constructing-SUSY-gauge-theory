import ChargeLimit.GLTail

/-! Exact separation of the rescaled homogeneous term into a physical outer shell and the standard radial annulus. -/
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

def band (i j : Fin 4) (L : ℝ) := (region L).indicator (density i j)

lemma density_scale (hL : 0 < L) (i j : Fin 4) (x : Space) :
    L^4 * density i j (L • x) = density i j x := by
  by_cases hx : ‖x‖ = 0
  · rw [norm_eq_zero.mp hx,smul_zero]
    simp [density,coord,Annulus.mixed,radial]
  simp only [density,coord,Annulus.mixed,radial,dilated_norm hL,PiLp.smul_apply,smul_eq_mul]
  field_simp
  ring

lemma tail_split (hm : 1 ≤ L) (i j : Fin 4) (x : Space) :
    scaled L (tailTerm i j) x = scaled L (band i j L) x + edge i j x := by
  have hL := zero_lt_one.trans_le hm
  by_cases h : ‖x‖ ≤ 1
  · have hd : ‖L • x‖ ≤ L := by rw [dilated_norm hL]; exact mul_le_of_le_one_right hL.le h
    simp [scaled,band,Set.indicator,Annulus.mem,tailTerm,edge,h,hd]
  have hh := lt_of_not_ge h
  have hd : L < ‖L • x‖ := by rw [dilated_norm hL]; exact lt_mul_of_one_lt_right hL hh
  have hg := hm.trans hd.le
  simp [scaled,band,Set.indicator,Annulus.mem,tailTerm,edge,hh,hg,hd.not_ge,density_scale hL]

lemma band_zero (hL : 0 < L) (i j : Fin 4) (hx : x ∉ zone) :
    scaled L (band i j L) x = 0 := by
  have hn : 1 < ‖x‖ := lt_of_not_ge fun h => hx (zone_ball h)
  have hd : L < ‖L • x‖ := by rw [dilated_norm hL]; exact lt_mul_of_one_lt_right hL hn
  simp [scaled,band,Set.indicator,Annulus.mem,hd.not_ge]

end ChargeLimit.VectorLoop
