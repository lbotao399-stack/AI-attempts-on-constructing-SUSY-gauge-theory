import SectorGap.FitScene

/-!
# Eventual joint admissibility

All three profiles fit at all centers of a spectator for every
sufficiently small scale. The cutoff does not depend on the center,
or on the representatives of the scaled functions.
-/

noncomputable section
namespace SectorGap.Fit
open Filter Topology MeasureTheory GoT LatticeGap.Xi LatticeDag.Xi

structure Profiles where
  χ₁ : Test
  χ₂ : Test
  ψ : Test
  sep : SepA [χ₁,χ₂]
  compact : HasCompactSupport ψ
  radial : ∀ x y, ‖x‖ = ‖y‖ → ψ x = ψ y
  unit : (∫ x, ψ x) = 1

variable {L : Type} {d : ℝ}

structure ReadyAt (s : Scene L d) (h₁ h₂ e : Test) : Prop where
  pairA : SepA [h₁,h₂]
  pair : s.law.sep d (h₁ :: h₂ :: tests s.l)
  field : s.law.sep d (e :: tests s.l)

theorem scaled_ne {a : ℝ} {z : E4} {χ₁ χ₂ h₁ h₂ : Test}
    (sep : SepA [χ₁,χ₂]) (e₁ : Scaled a z χ₁ h₁) (e₂ : Scaled a z χ₂ h₂)
    {x y : E4} (hx : x ∈ tsupport h₁) (hy : y ∈ tsupport h₂) : x ≠ y := by
  rintro rfl
  have t := (List.pairwise_cons.mp sep.2).1 χ₂ (by simp)
  exact Set.disjoint_left.mp t (pull e₁ hx) (pull e₂ hy)

theorem ready (hd : 0 < d) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) (hp : ∀ j, 0 < r j)
    (s : Scene L d) (p : Profiles) :
    ∀ᶠ j in atTop, ∀ z ∈ s.K, ∀ h₁ h₂ e : Test,
      Scaled (r j) z p.χ₁ h₁ → Scaled (r j) z p.χ₂ h₂ →
      Scaled (r j) z p.ψ e → ReadyAt s h₁ h₂ e := by
  have c₁ := p.sep.1 p.χ₁ (by simp)
  have c₂ := p.sep.1 p.χ₂ (by simp)
  filter_upwards [shrink_clear hd hr hp c₁ s.compact s.sep s.clear,
    shrink_clear hd hr hp c₂ s.compact s.sep s.clear,
    shrink_clear hd hr hp p.compact s.compact s.sep s.clear,
    short_range hr hp c₁ c₂ hd] with j b₁ b₂ b₃ near z hz h₁ h₂ e t₁ t₂ t₃
  have a₁ := compact_scaled (hp j) t₁ c₁
  have a₂ := compact_scaled (hp j) t₂ c₂
  have b := b₁ z hz h₁ t₁
  have ne := fun {x y : E4} (hx : x ∈ tsupport h₁) (hy : y ∈ tsupport h₂) =>
    scaled_ne p.sep t₁ t₂ hx hy
  have dis : Disjoint (tsupport h₁) (tsupport h₂) :=
    Set.disjoint_left.mpr fun _ hx hy => ne hx hy rfl
  have rel (x : E4) (hx : x ∈ tsupport h₁) (y : E4) (hy : y ∈ tsupport h₂) :
      x - y ∉ s.law.excluded d := by
    cases s.law with
    | A => exact fun he => ne hx hy (sub_eq_zero.mp he)
    | P => exact (apart_iff d x y).mp (short_apart (ne hx hy) (near z h₁ h₂ t₁ t₂ x hx y hy))
  refine ⟨?_,front.mpr ⟨front.mpr ⟨s.sep,a₂,b₂ z hz h₂ t₂⟩,a₁,b.1,?_⟩,
    front.mpr ⟨s.sep,compact_scaled (hp j) t₃ p.compact,b₃ z hz e t₃⟩⟩
  · simp [SepA,a₁,a₂,dis]
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact rel
    · exact b.2 f hf

/-- A row of the test at a single scale. No auxiliary smooth choice
is part of the data. Every allowed dilation can be tested. -/
structure Active (L : Type) (d : ℝ) (p : Profiles) (a : ℝ) (on : Scene L d → Prop) where
  s : Scene L d
  live : on s
  z : E4
  mem : z ∈ s.K
  h₁ : Test
  h₂ : Test
  e : Test
  first : Scaled a z p.χ₁ h₁
  second : Scaled a z p.χ₂ h₂
  last : Scaled a z p.ψ e
  safe : ReadyAt s h₁ h₂ e

theorem scaled_unique {a : ℝ} {z : E4} {χ h k : Test} (e : Scaled a z χ h)
    (f : Scaled a z χ k) : h = k := by
  ext x
  exact (e x).trans (f x).symm

#print axioms SectorGap.Fit.scaled_ne
#print axioms SectorGap.Fit.ready
#print axioms SectorGap.Fit.scaled_unique
end SectorGap.Fit
