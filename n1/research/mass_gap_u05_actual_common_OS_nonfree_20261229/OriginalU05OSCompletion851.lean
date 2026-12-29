import XuGap.OriginalU05OSCore851
import Mathlib.Analysis.Normed.Module.Completion
open scoped ComplexConjugate InnerProductSpace
open UniformSpace
namespace XuGap.NativeSchwartz
noncomputable section
universe u
variable {V : Type u} [AddCommGroup V] [Module ℂ V]
theorem originalU05OSCompletion851 (c : PreInnerProductSpace.Core ℂ V) :
    ∃ (H : Type u) (ng : NormedAddCommGroup H),
      letI : NormedAddCommGroup H := ng
      ∃ (ip : InnerProductSpace ℂ H),
      letI : InnerProductSpace ℂ H := ip
      ∃ (_ : CompleteSpace H) (read : V →ₗ[ℂ] H),
        DenseRange read ∧ (∀ x y, ⟪read x,read y⟫_ℂ = c.inner x y) ∧
          ∀ x, read x = 0 ↔ (c.inner x x).re = 0 := by
  letI : PreInnerProductSpace.Core ℂ V := c
  letI : SeminormedAddCommGroup V := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ V := {
    toNormedSpace := InnerProductSpace.Core.toSeminormedSpace (𝕜 := ℂ)
    toInner := c.toInner
    norm_sq_eq_re_inner x := by
      change (Real.sqrt (c.inner x x).re)^2 = _
      exact Real.sq_sqrt (c.re_inner_nonneg x)
    conj_inner_symm := c.conj_inner_symm
    add_left := c.add_left
    smul_left := c.smul_left }
  let H := Completion V
  let read : V →ₗ[ℂ] H := (Completion.toComplₗᵢ : V →ₗᵢ[ℂ] H).toLinearMap
  refine ⟨H,inferInstance,inferInstance,inferInstance,read,?_,?_,?_⟩
  · exact Completion.denseRange_coe
  · intro x y
    exact Completion.inner_coe x y
  · intro x
    have h : ⟪read x,read x⟫_ℂ = c.inner x x := Completion.inner_coe x x
    rw [←h]
    change read x = 0 ↔ RCLike.re (⟪read x,read x⟫_ℂ) = 0
    rw [←norm_sq_eq_re_inner]
    simpa only [pow_eq_zero_iff (by norm_num : (2:ℕ) ≠ 0)] using (norm_eq_zero.symm : read x = 0 ↔ ‖read x‖ = 0)
#print axioms originalU05OSCompletion851
end
end XuGap.NativeSchwartz
