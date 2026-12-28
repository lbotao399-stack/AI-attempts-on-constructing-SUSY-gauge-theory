import LocalBounds.WholeDomain
import LocalBounds.BracketBounds

/-!
The same two limiting points that provide the two inner gradients
are exactly the two variations of the limiting even point on D × D.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

open Continuum (Point)
variable {z : Z} {W : ℕ → Ops D} {M : ℝ} {N : ℕ}


theorem Compose.whole_variation (m : Motion s) (h : wholeBounds s W M N)
    {B : ℝ} {d : ℕ} {Q : Ops D} (k : wholeBounds s (wordBracket Q W) B d) :
    formVariation (limitPoint m h) (limitPoint m k) Q.act Q.dagger.act := by
  intro x y
  refine tendsto_nhds_unique (word_form_limit m k x y)
    (((word_form_limit m h (Q.dagger.act x) y).sub (word_form_limit m h x (Q.act y))).congr' ?_)
  filter_upwards with i
  have a := Q.dagger.pair
  rw [Continuum.Ops.involution] at a
  change _ = ⟪x,Q.act ((W i).act y) - (W i).act (Q.act y)⟫_ℂ
  rw [inner_sub_right,a]

theorem Compose.ray_variations (q : Charges g φ) (hz : det z (perp z) = 1)
    (h : wholeBounds s W M N) :
    let Q := rayOp q z
    formVariation (limitPoint m h) (limitPoint m (ray_bounds q hz h).1) Q.act Q.dagger.act ∧
    formVariation (limitPoint m h) (limitPoint m (ray_bounds q hz h).2) Q.dagger.act Q.act := by
  refine ⟨whole_variation m h (ray_bounds q hz h).1,?_⟩
  have a := whole_variation m h (ray_bounds q hz h).2
  rw [Continuum.Ops.involution] at a
  exact a

#print axioms XuGap.Compose.whole_variation
#print axioms XuGap.Compose.ray_variations
end XuGap
