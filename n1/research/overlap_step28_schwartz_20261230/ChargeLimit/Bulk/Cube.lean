import ChargeLimit.Bulk.Localized

/-! A lower bound with an absolute cost per coarse cell, uniform down to arbitrarily small angular radii. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open LocalHaar (Space put)
open TreeHaar (Free fill)
open Force (chord faces)
open Fluctuation (pf)
variable {N : ℕ+} {β r s t a b d k u l : ℝ} {c : SU2 → ℝ} {V : GaugeField N}
  {U : GaugeField (N*2)} {F : Links (Free N)} {A : Tree.Links N} {W : LocalHaar.Window}

structure CubeBound (c : SU2 → ℝ) where
  radius : ℝ
  pos : 0 < radius
  value : ℝ
  good : 0 < value
  lower : ∀ (N : ℕ+) {β r : ℝ}, 0 ≤ β → 0 < r → β*r^2 ≤ 1 → r ≤ radius →
    fieldFactor N β * (value * r^147)^count N ≤ cube β c r N

theorem cube_bound (hc : IsCutoff c) : Nonempty (CubeBound c) := by
  obtain ⟨D⟩ := scaling
  obtain ⟨S⟩ := massless
  obtain ⟨B⟩ := fiber_bound hc
  obtain ⟨W⟩ := LocalHaar.uniform
  have hk := S.steps
  have he := B.good
  have hs := S.good
  have hd := D.pos
  have hw := chartFactor_pos W
  refine ⟨⟨min B.radius (min S.radius (min W.a (W.d/2))),
    lt_min B.pos (lt_min S.pos (lt_min W.pos (half_pos W.core))),
    B.value * S.a * (chartFactor W * D.a^3)^4 / (2*S.k),by positivity,?_⟩⟩
  intro N β r hb hr hu ht
  simp only [le_min_iff] at ht
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ht
  exact initial D S B W hc N hb hr hu h₁ h₂ (h₃.trans W.small) h₃ h₄

end ChargeLimit.Bulk
