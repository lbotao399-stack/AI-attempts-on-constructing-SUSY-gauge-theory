import ChargeLimit.HaarPositive

/-! Local density of a finite product of the paper Haar law, with a common factor for every translated center. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
variable {x y : Links E} {u v : Space E} {a b d : ℝ}

theorem coordinate_law (E : Type) [Fintype E] :
    ∃ a d : ℝ, 0 < a ∧ 0 < d ∧ ∃ w : Space E → ℝ,
      ContinuousOn w (closedBall 0 a) ∧ 0 < w 0 ∧
      (∀ u ∈ closedBall (0:Space E) a, get (put u) = u) ∧
      ∀ (z : Links E) (f : Links E → ℝ), Continuous f →
        (∀ y, f (z*y) ≠ 0 → y ∈ closedBall (1:Links E) d) →
        (∫ g, f g ∂law E) = ∫ u in closedBall (0:Space E) a, w u * f (z * put u) := by
  obtain ⟨P⟩ := regular E
  obtain ⟨D⟩ := P.core
  refine ⟨P.a,D.d,P.pos,D.pos,D.density,D.density_cont,D.density_pos,P.read,?_⟩
  intro z f hf hs
  have he := D.formula (f:=fun y => f (z*y)) (hf.comp (continuous_const.mul continuous_id)) hs
  conv_lhs =>
    rw [← (Haar.left z).map_eq,integral_map (Haar.left z).measurable.aemeasurable
      hf.aestronglyMeasurable]
  exact he

end ChargeLimit.LocalHaar
