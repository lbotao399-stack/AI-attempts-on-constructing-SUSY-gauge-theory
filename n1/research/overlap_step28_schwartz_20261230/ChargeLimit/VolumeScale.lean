import ChargeLimit.VolumeTube

/-! The parameter has real dimension three. All auxiliary Lebesgue normalizations cancel. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Gibbs

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

namespace Volume
open Tree (Vec)
open Chart (link)
open Chart.Coordinates (log link_continuous)
variable {a b J K : ℝ}

variable (ν : Measure Vec) [ν.IsAddHaarMeasure]

lemma scale (hr : 0 < r) :
    (ν (ball (0:Vec) r)).toReal = r^3 * (ν (ball (0:Vec) 1)).toReal := by
  have he : Module.finrank ℝ Vec = 3 := by simp [Vec]
  rw [ν.addHaar_ball_of_pos _ hr,he,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]

lemma unit_pos : 0 < (ν (ball (0:Vec) 1)).toReal :=
  ENNReal.toReal_pos (measure_ball_pos ν _ one_pos).ne' measure_ball_ne_top

theorem upper_mass (ha : 0 < a) (hR : 0 < R)
    (h : ∀ g : SU2, sectionAt a r g ⊆ ball (log g) R) :
    mass r * a^3 ≤ R^3 := by
  let m : Measure Vec := Measure.addHaar
  have ht := ENNReal.toReal_mono measure_ball_ne_top (upper m h)
  rw [ENNReal.toReal_mul,scale m ha,scale m hR,← mul_assoc] at ht
  exact le_of_mul_le_mul_right ht (unit_pos m)

theorem lower_mass (ha : 0 < a) (hR : 0 < R)
    (h : ∀ g ∈ cap b, ball (log g) R ⊆ sectionAt a r g) :
    mass b * R^3 ≤ mass r * a^3 := by
  let m : Measure Vec := Measure.addHaar
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top _ _) measure_ball_ne_top)
    (lower m h)
  rw [mul_comm (m _),ENNReal.toReal_mul,ENNReal.toReal_mul,scale m ha,scale m hR,
    ← mul_assoc,← mul_assoc] at ht
  exact le_of_mul_le_mul_right ht (unit_pos m)

end Volume

end ChargeLimit.Gibbs
