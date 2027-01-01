import ChargeLimit.IRCurvature
import ChargeLimit.IREven
import ChargeLimit.IRAngular

/-! One estimate for the entire shifted Brillouin mesh, including the lowest modes. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Infrared

open Matrix
open Dispersion (Spin Momentum Phase phase defect sine mass energy)
open Screening (offset spin prod)
variable {i j : Fin 4} {r s t : ℝ} {u v : Space}

def Allowed (j : Fin 4) (r : ℝ) (u : Space) (t : ℝ) :=
  ∀ s : ℝ, |s| ≤ t → (r,u,s) ∈ zone j

theorem uniform (i j : Fin 4) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {r : ℝ} {u : Space} {t : ℝ}, 0 ≤ t → Allowed j r u t →
      |Screening.even (curve i j r u) t - coefficient i j u * t^2| ≤ C * (r+t) * t^2 := by
  obtain ⟨C,hC,h⟩ := compact_lip i j
  refine ⟨C,hC,?_⟩
  intro r u t ht ha
  have hp := ha 0 (by simpa using ht)
  have hr : 0 ≤ r := hp.1.1
  have hu : ‖u‖ = 1 := hp.2.1
  let p : Data := (r,u,0)
  apply even_error (f':=fun s => dir (model i j) (slide p s))
    (f'':=fun s => dir (dir (model i j)) (slide p s)) ht (by positivity)
  · exact fun s hs => direction (p:=p) (t:=s) (regular i (ha s hs))
  · exact fun s hs => direction (p:=p) (t:=s) (dir_smooth (regular i (ha s hs)))
  intro s hs
  rw [← base_deriv hu]
  exact (h _ (ha s hs) _ (base j hu)).trans
    (mul_le_mul_of_nonneg_left (distance hr hs u) hC)

end ChargeLimit.Infrared
