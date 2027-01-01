import ChargeLimit.BoxMetric

/-! Two uniform radii for localization at a variable angular scale. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Saddle

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open LocalHaar (Space put get)
open Chart (diag hessian)
variable {x : Links E} {u : Space E} {A q : Links E → ℝ} {a t M : ℝ}

open Asymptotic (Phase form cost increment gaussianMass dim normal)
variable {v : Space E} {δ ρ K B L : ℝ}

structure Geometry where
  W : LocalHaar.Window
  J : ℝ
  large : 0 < J
  b : ℝ
  pos : 0 < b
  p : ℝ
  core : 0 < p
  le : b ≤ W.d
  edge : ∀ {E : Type} [Fintype E] (x : Links E) (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
    dist x 1 ≤ b*ρ → ‖get x‖ ≤ ρ ∧ Asymptotic.size (get x) ≤ J * Gibbs.distSq x 1
  inner : ∀ {E : Type} [Fintype E] (u : Space E) (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
    ‖u‖ ≤ p*ρ → ‖u‖ ≤ W.a ∧ dist (put u) 1 ≤ b*ρ/2

theorem geometry : Nonempty Geometry := by
  obtain ⟨W⟩ := LocalHaar.uniform
  obtain ⟨b₀,J,hb₀,hj,h⟩ := Asymptotic.read_bound
  obtain ⟨b₁,hb₁,h₁⟩ := inverse_scale
  obtain ⟨C,hC,h₂⟩ := forward_scale
  let b := min W.d (min b₀ b₁)
  have hb : 0 < b := lt_min W.core (lt_min hb₀ hb₁)
  let p := min W.a (b/2/C)
  have hp : 0 < p := lt_min W.pos (div_pos (half_pos hb) hC)
  refine ⟨⟨W,J,hj,b,hb,p,hp,min_le_left _ _,?_,?_⟩⟩
  · intro E _ x ρ hr hs hx
    have hl : b ≤ min b₀ b₁ := min_le_right _ _
    exact ⟨h₁ x ρ hr hs (hx.trans (mul_le_mul_of_nonneg_right
      (hl.trans (min_le_right _ _)) hr.le)),h x ((hx.trans
      (mul_le_of_le_one_right hb.le hs)).trans (hl.trans (min_le_left _ _)))⟩
  intro E _ u ρ hr hs hu
  have hl : ‖u‖ ≤ W.a := (hu.trans (mul_le_of_le_one_right hp.le hs)).trans (min_le_left _ _)
  have he : C * p ≤ b/2 := (le_div_iff₀' hC).mp (min_le_right _ _)
  refine ⟨hl,((h₂ u (hl.trans W.small)).trans (mul_le_mul_of_nonneg_left hu hC.le)).trans ?_⟩
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right he hr.le).trans_eq (by ring)

end ChargeLimit.Saddle
