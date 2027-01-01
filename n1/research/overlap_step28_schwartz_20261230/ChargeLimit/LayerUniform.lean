import ChargeLimit.LayerExpansion

/-! The full relative layer admits one common fourth-order remainder on the logarithmic band. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator
namespace ChargeLimit.BoxLaw

open Chart (Index Bounds hessian action here read slot line)
open FreeHessian (I idx)
open LocalResponse (steps Damped Core Coarse cross lift)
open Force (Face faces visits)
open Brascamp.Mesh (Lower Potential Regular Smooth mean covariance cost Centered)
variable {N : ℕ+} {c : SU2 → ℝ} {β r a b t s κ p q K M : ℝ}
variable {i j : I N} {x y z : Index N} {X Y Z : Chart.Field N} {f : Face N}
variable {u v w : Flat N} {W : Chart.Field N} {δ : ℝ}
variable {L : Bounds c} {F G : Flat N → ℝ} {C : ℝ}
open Chart (Box)
open FreeHessian (readL)
open Laplace.Probe (diff)
open FreeHessian (stars)
open Brascamp.Mesh (partialAt)
variable {d e : Coarse N}
variable {c' : SU2 → ℝ} {T : Setup c'} {η : ℝ}
open Brascamp.Mesh (domain density total moment)
open Laplace.Probe (turns Spins)
variable {P Q : Chart.Field N → ℝ}
open Laplace.Probe (Jet)
variable {B D : ℝ}
open Brascamp.Mesh (measurable_domain mean_mono mean_scale mean_const)
open Laplace.Probe (residual residual_smooth residual_vanishes)
variable {m : ℕ}

theorem Scores.expansion (h : Scores K) (b : CutBound c M) (T : Setup c)
    (hb : 1 ≤ β) (hp : risk N β T.a ≤ 1/2)
    (hg : ∀ {Y : Chart.Field N}, Reversed Y → ‖Y‖ ≤ 1 →
      avg T.r β (cover K β T.a (centeredScore β Y)) ≤ fuelBound + 1) :
    Expansion T.r β c N (min (reach K T.a) (logRange (layerFactor K M)))
      (logCost (layerFactor K M)) := by
  have he := T.surface_zero hb hp
  refine ⟨he,?_,?_⟩
  · intro Y ho hy
    rw [layerForm_eq,abs_neg]
    exact ((divide_two he _).trans (h.curvature b T hb ho hy (hg ho hy))).trans
      (mul_le_mul_of_nonneg_right (logCost_ge _) (sq_nonneg _))
  intro Y t ho hy ht
  obtain ⟨hs,hl⟩ := le_min_iff.mp ht
  exact layer_estimate (layerFactor_pos h.phase.pos b.pos) he hl
    (h.curvature b T hb ho hy (hg ho hy))
    (h.taylor b T hb ho hy (segment h.phase.pos hs) (hg ho hy))

theorem Setup.expansion (T : Setup c) :
    ∃ C δ B : ℝ, 0 < C ∧ 0 < δ ∧ 0 < B ∧
      ∀ {N : ℕ+} {β : ℝ}, Band C N β → 1 ≤ β ∧ Expansion T.r β c N δ B := by
  obtain ⟨K,h⟩ := scores
  obtain ⟨M,b⟩ := T.profile.four
  obtain ⟨C,hC,hb⟩ := h.uniform T
  obtain ⟨D,hD,hd⟩ := risk_band T.pos
  have hp := layerFactor_pos h.phase.pos b.pos
  refine ⟨max C D,_,_,lt_max_of_lt_left hC,lt_min (reach_pos h.phase.pos T.pos)
    (logRange_pos hp),logCost_pos hp,?_⟩
  intro N β ht
  obtain ⟨hβ,hg⟩ := hb (ht.mono (le_max_left _ _))
  exact ⟨hβ,h.expansion b T hβ (hd (ht.mono (le_max_right _ _))).2 hg⟩

end ChargeLimit.BoxLaw
