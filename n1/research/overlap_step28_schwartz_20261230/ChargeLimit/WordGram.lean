import ChargeLimit.SharpRestriction
import Mathlib.Analysis.InnerProductSpace.Completion

/-! Gram representation for arbitrary finite linear combinations
of word labels. The original space need not be separated. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}

def wordNorm (G : Entries D) (x : D) := Real.sqrt (G x x).re

structure Gram (G : Entries D) : Prop where
  adjoint : ∀ x y, star (G x y) = G y x
  positive : ∀ x, 0 ≤ (G x x).re

structure Carrier (G : Entries D) where
  H : Type
  [group : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  words : Words D H
  form : ∀ x y, ⟪words.eval x,words.eval y⟫_ℂ = G x y

attribute [instance] Carrier.group Carrier.inner Carrier.complete

theorem Gram.complete (h : Gram G) : Nonempty (Carrier G) := by
  letI : PreInnerProductSpace.Core ℂ D := {
    inner := fun x y => G x y
    conj_inner_symm := fun x y => h.adjoint y x
    add_left := fun x y z => by simp only [map_add,LinearMap.add_apply]
    smul_left := fun x y c => by
      simp only [map_smulₛₗ,LinearMap.smul_apply,smul_eq_mul]
    re_inner_nonneg := h.positive }
  letI : SeminormedAddCommGroup D :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜:=ℂ)
  letI : InnerProductSpace ℂ D := InnerProductSpace.ofCore _
  let W : Words D (UniformSpace.Completion D) :=
    ⟨UniformSpace.Completion.toComplₗᵢ.toLinearMap,UniformSpace.Completion.denseRange_coe⟩
  have hf (x y : D) : ⟪W.eval x,W.eval y⟫_ℂ = G x y := by
    change ⟪(x : UniformSpace.Completion D),(y : UniformSpace.Completion D)⟫_ℂ = G x y
    rw [UniformSpace.Completion.inner_coe]
    rfl
  exact ⟨{ H := UniformSpace.Completion D, words := W, form := hf }⟩

def Gram.carrier (h : Gram G) : Carrier G := h.complete.some

namespace Carrier
variable (C : Carrier G)

abbrev eval := C.words.eval

lemma square (x : D) : (G x x).re = ‖C.eval x‖ ^ 2 := by
  rw [← C.form]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) (C.eval x)

lemma length (x : D) : ‖C.eval x‖ = wordNorm G x := by
  rw [wordNorm,C.square,Real.sqrt_sq (norm_nonneg _)]

include C in
theorem gram : Gram G where
  adjoint x y := by rw [← C.form,← C.form,star_inner_eq]
  positive x := (C.square x).symm ▸ sq_nonneg _

end Carrier
end ChargeLimit.Heat
