import ToVKClaim
import FdSharpWeight
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! Restrict to compact spatial tests before taking an algebraic extension.
No growth assumptions on the density at spatial infinity are needed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open GoT GoT.Theory OsReflection FieldReconstruction
namespace GapWords

def compactTests : Submodule ℂ SpaceTest where
  carrier := {g | HasCompactSupport (g : (Fin 3 → ℝ) → ℂ)}
  zero_mem' := HasCompactSupport.zero
  add_mem' := fun {_ _} u v => HasCompactSupport.add u v
  smul_mem' c _ u := HasCompactSupport.comp_left u (g := fun z : ℂ => c • z) (by simp)

theorem integral_functional (ρ : (Fin 3 → ℝ) → ℂ) (c : Continuous ρ) :
    ∃ d : SpaceTest →ₗ[ℂ] ℂ, ∀ g : SpaceTest, HasCompactSupport g → d g = ∫ y, g y * ρ y := by
  have e (g : compactTests) : Integrable (fun y => g.val y * ρ y) :=
    (g.val.continuous.mul c).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (f' := ρ) g.property)
  let l : compactTests →ₗ[ℂ] ℂ :=
    { toFun := fun g => ∫ y, g.val y * ρ y
      map_add' := by
        intro g k
        simp only [Submodule.coe_add,SchwartzMap.add_apply,add_mul,integral_add (e g) (e k)]
      map_smul' := by
        intro a g
        simp only [Submodule.coe_smul_of_tower,SchwartzMap.smul_apply,smul_eq_mul,mul_assoc,
          integral_const_mul,RingHom.id_apply] }
  obtain ⟨d,h⟩ := l.exists_extend
  exact ⟨d,fun g hg => LinearMap.congr_fun h ⟨g,hg⟩⟩

theorem in_band {t τ : ℝ} (p : t ∈ Ioo 0 τ) (y : Fin 3 → ℝ) :
    planeEmbed y + clock t ∈ band τ := by
  change 0 ≤ (planeEmbed y + clock t) 0 ∧ (planeEmbed y + clock t) 0 ≤ τ
  rw [PiLp.add_apply,embed_zero,clock_component,zero_add]
  exact ⟨p.1.le,p.2.le⟩

theorem fibres {τ : ℝ} {ρ : E4 → ℂ} (c : ContinuousOn ρ (band τ)) :
    ∃ d : ℝ → SpaceTest →ₗ[ℂ] ℂ, ∀ t ∈ Ioo 0 τ, ∀ g : SpaceTest, HasCompactSupport g →
      d t g = ∫ y, g y * ρ (planeEmbed y + clock t) := by
  have e (t : ℝ) : ∃ d : SpaceTest →ₗ[ℂ] ℂ, t ∈ Ioo 0 τ →
      ∀ g : SpaceTest, HasCompactSupport g → d g = ∫ y, g y * ρ (planeEmbed y + clock t) := by
    by_cases h : t ∈ Ioo 0 τ
    · obtain ⟨d,k⟩ := integral_functional (fun y => ρ (planeEmbed y + clock t))
        (c.comp_continuous (planeEmbed.continuous.add continuous_const) (in_band h))
      exact ⟨d,fun _ => k⟩
    exact ⟨0,fun m => (h m).elim⟩
  exact Classical.axiomOfChoice e

#print axioms GapWords.compactTests
#print axioms GapWords.integral_functional
#print axioms GapWords.in_band
#print axioms GapWords.fibres
end GapWords
