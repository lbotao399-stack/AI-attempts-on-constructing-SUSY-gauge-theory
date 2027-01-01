import ChargeLimit.CoordinateField
import Paper.Functional

/-! A single regularity threshold for all lattice sizes. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.ComplexLink

open Matrix
open Tree (Vec Mat)
variable {i j a b : Fin 3} {z : ℂ} {v : Vec}

open Force (chord)
open Forest (linkSq)
variable {N : ℕ+} {V : GaugeField N}

def square (g : Fin 4 → SU2) := g 0 * g 1 * (g 2 * g 3)⁻¹

theorem square_radius : ∃ d : ℝ, 0 < d ∧ ∀ g : Fin 4 → SU2, (∀ i, chord (g i) < d) →
    ‖adjoint (square g) - 1‖ ≤ 1/60 := by
  have hs : Continuous square := by unfold square; fun_prop
  have hc : Continuous (fun g => ‖adjoint (square g) - 1‖) :=
    ((adjoint_continuous.comp hs).sub continuous_const).norm
  have he : ∀ᶠ g : (Fin 4 → SU2) in 𝓝 1, ‖adjoint (square g) - 1‖ < 1/60 :=
    (hc.tendsto 1).eventually (gt_mem_nhds (by simp [square,adjoint_one]))
  obtain ⟨d,hd,h⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨d,hd,fun g hg => (show ‖adjoint (square g) - 1‖ < 1/60 from h ?_).le⟩
  rw [mem_ball,dist_pi_lt_iff hd]
  intro i
  change dist (g i).val (1:Mat) < d
  rw [dist_eq_norm]
  exact hg i

theorem regular : ∃ δ : ℝ, 0 < δ ∧ ∀ {N : ℕ+} (V : GaugeField N),
    linkSq chord V < δ → Regular V := by
  obtain ⟨d,hd,h⟩ := square_radius
  refine ⟨d^2,by positivity,?_⟩
  intro N V hV x i j _
  have ht := Chart.Coordinates.inside hV hd
  apply h ![V (x,i),V (x+unitStep i,j),V (x,j),V (x+unitStep j,i)]
  intro k
  fin_cases k <;> exact ht _

end ChargeLimit.ComplexLink
