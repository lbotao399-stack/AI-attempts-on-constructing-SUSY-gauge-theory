import ChargeLimit.ToneTravel

/-! Quadratic phase gain after pairing the two real inputs. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.GaugeWave

open LocalResponse (Coarse steps cross spike kernel)
open Screening (probe shape tone mesh mesh_pos phaseOf rootOf)
open Fluctuation (gaugeForm)
variable {N : ℕ+} {i j : Fin 4} {x y cut : Lattice N} {c : SU2 → ℝ} {n : ℕ}
open Screening (cosSite sinSite)

def corr (cut : Lattice N) (j : Fin 4) (x y : Lattice N) :=
  cosSite cut j x * cosSite cut j y + sinSite cut j x * sinSite cut j y

lemma loss (cut x y : Lattice N) (j : Fin 4) :
    1 - corr cut j x y = ‖tone cut j y - tone cut j x‖^2 / 2 := by
  have hx := Screening.squares cut j x
  have hy := Screening.squares cut j y
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  unfold corr
  unfold cosSite sinSite at *
  linarith only [hx,hy]

theorem cancellation (cut x y : Lattice N) (i j : Fin 4) :
    |corr cut j x y - corr cut i x y| ≤ (mesh N/2)^2 * (sep i x y:ℝ)^2 / 2 := by
  have h (j : Fin 4) : 0 ≤ 1 - corr cut j x y ∧
      1 - corr cut j x y ≤ (mesh N/2)^2 * (sep i x y:ℝ)^2 / 2 := by
    rw [loss,← mul_pow]
    exact ⟨by positivity,div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (travel cut x y i j) 2) (by norm_num)⟩
  exact abs_le.mpr ⟨by linarith only [(h j).2,(h i).1],by linarith only [(h i).2,(h j).1]⟩

end ChargeLimit.GaugeWave
