import SelectedSector.PowerError
import Mathlib.Topology.Order.Compact

/-! The error can be tested along arbitrary moving directions.
An eventual maximum may be chosen without any regularity of the
maximizing direction as a function of the radius. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

variable {K : Type} [TopologicalSpace K] [CompactSpace K] [Nonempty K]
    {e : ℝ → K → ℂ}

theorem uniform_paths (hc : ∀ᶠ t in atTop, Continuous (e t)) :
    (∀ y : ℝ → K, PowerError (fun t => e t (y t))) ↔
      ∃ b δ : ℝ, 0 ≤ b ∧ 0 < δ ∧ ∀ᶠ t in atTop, ∀ z, ‖e t z‖ ≤ b * Real.exp (-δ*t) := by
  constructor
  · intro h
    have m (t : ℝ) : ∃ x, Continuous (e t) → ∀ z, ‖e t z‖ ≤ ‖e t x‖ := by
      by_cases hx : Continuous (e t)
      · obtain ⟨x,_,hx'⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hx.norm.continuousOn
        exact ⟨x,fun _ z => hx' (mem_univ z)⟩
      exact ⟨Classical.arbitrary K,fun h₁ => (hx h₁).elim⟩
    choose y hy using m
    obtain ⟨b,δ,hb,hd,g⟩ := h y
    refine ⟨b,δ,hb,hd,?_⟩
    filter_upwards [hc,g] with t ht gt z
    exact (hy t ht z).trans gt
  · rintro ⟨b,δ,hb,hd,g⟩ y
    exact ⟨b,δ,hb,hd,g.mono fun t ht => ht (y t)⟩

theorem PowerError.congr {f g : ℝ → ℂ} (e : PowerError f) (h : f =ᶠ[atTop] g) :
    PowerError g := by
  obtain ⟨b,δ,hb,hd,u⟩ := e
  exact ⟨b,δ,hb,hd,(u.and h).mono fun t ht => ht.2 ▸ ht.1⟩

#print axioms XuGap.SelectedSector.uniform_paths
#print axioms XuGap.SelectedSector.PowerError.congr
end XuGap.SelectedSector
