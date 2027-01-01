import ChargeLimit.GLHomogeneous
import ChargeLimit.ScreenJetSum

/-! An exact external Taylor coefficient obtained by differentiating a polynomial identity near zero. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {p q : Fin 4}
open Complex (I)

def leading (i j : Fin 4) (u : Space) :=
  8 * (4*u i^2 - 16*u i^2*u j^2 - 4)

lemma numerator (e : i ≠ j) (hu : ‖u‖ = 1) :
    (fun s => total i j 0 0 u s * Infrared.input u j s) =ᶠ[𝓝 0]
      (fun s => 16 * Infrared.input u j s - 32 * (u i^2 + s*s)) := by
  filter_upwards [Infrared.input_near u j] with s hs
  rw [total_limit e hu,sub_mul,div_mul_cancel₀ _ hs,sq s]

theorem coefficient_limit (e : i ≠ j) (hu : ‖u‖ = 1) :
    coefficient i j 0 0 u = leading i j u := by
  have hx := Infrared.input_jet u j
  have hy := (Screening.jet (total_smooth i j (Safe.zero hu))).mul hx
  have hz := ((Screening.Jet.const (16:ℝ)).mul hx).sub
    ((Screening.Jet.const (32:ℝ)).mul
      ((Screening.Jet.const (u i^2)).add (Infrared.jet_id.mul Infrared.jet_id)))
  obtain ⟨h₀,h₁,h₂⟩ := (hy.congr (numerator e hu)).unique hz
  unfold leading coefficient
  linear_combination h₂ - 2 * u j * h₁ + (4*u j^2-1) * h₀

end ChargeLimit.VectorLoop
