import XuGap.SectorCoefficient
import XuGap.MagneticMargins

/-!
# The same nonzero chiral coefficient in the separated products and in a sector
-/
noncomputable section
open Filter Topology
namespace XuGap
variable {V W E Y D : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
open MeasureTheory
variable {α β : Type} {l : Filter α} {p : Filter β}
    {i : V →ₗ[ℂ] E} {q : V →ₗ[ℂ] W} {d : Y →ₗ[ℂ] E}
    {a : W →L[ℂ] D} {b : α → W →L[ℂ] D}
    {x : α → V} {m : α → β → E →ₗ[ℂ] ℂ} {P : β → ℂ} {ξ : ℂ} {C : ℝ}
variable {G : Type} [MeasurableSpace G] {μ : Measure G} [IsFiniteMeasure μ]
    {A : Set G} {c Z : ℝ} {y : α → V} {v : ℂ}

theorem common_chiral [l.NeBot] [p.NeBot] [FiniteDimensional ℂ W] [FiniteDimensional ℂ D]
    (f : AuxiliaryRead l p i d x m P ξ C)
    (h : MagneticIntegralPatch p μ A c Z P)
    (s : ReadsSector l i d y ξ v)
    (g : WardExact i q d) (ha : Function.Injective a)
    (hb : Tendsto b l (𝓝 a))
    (t : Tendsto (fun r => b r (q (x r))) l (𝓝 0))
    {b' : α → W →L[ℂ] D} (hb' : Tendsto b' l (𝓝 a))
    (t' : Tendsto (fun r => b' r (q (y r))) l (𝓝 0)) :
    Tendsto P p (𝓝 ξ) ∧ 0 < ξ.re ∧ ξ.im = 0 ∧ μ.real A * c / Z ≤ ξ.re ∧
    v^2 = ξ ∧ v ≠ 0 ∧ Real.sqrt (μ.real A * c / Z) ≤ ‖v‖ ∧
    ∀ t : ℝ, |t| ≤ 1 → (rootFactor v t)⁻¹ * rootFactor v t = 1 ∧
      ‖(rootFactor v t)⁻¹‖ ≤ (7/4 * Real.sqrt (μ.real A * c / Z))⁻¹ := by
  have r := f.transfer g ha hb t
  obtain ⟨u,z,k⟩ := h.positive r
  have j := s.squared g ha hb' t'
  have e := div_pos (mul_pos h.mass h.floor) h.cap
  obtain ⟨a',w⟩ := magnetic_root_lower e k j
  exact ⟨r,u,z,k,j,a',w,fun _ ht => magnetic_root_inverse e k j ht⟩

#print axioms XuGap.common_chiral
end XuGap
