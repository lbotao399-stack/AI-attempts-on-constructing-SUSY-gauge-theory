import CompanionMode

/-! Spectral projection onto the low modes. For the half-overlap,
these modes are exactly the kernel, so the same gap holds on its
orthogonal complement. The threshold may equal one. -/
set_option autoImplicit false
set_option maxRecDepth 6000
noncomputable section
open YM YM.CF
open Actual1655.Spectral
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra
namespace Actual1655.EvenFlux
variable {I : Type} [Fintype I] [DecidableEq I]

theorem companion_column (V : UNI I) (d : I → ℝ) (i : I) :
    ∃ x : I → ℂ, x ≠ 0 ∧ spectral V d *ᵥ x = (d i:ℂ) • x := by
  let e : I → ℂ := Pi.single i 1
  have act : Matrix.diagonal (fun j => (d j:ℂ)) *ᵥ e = (d i:ℂ) • e := by
    funext j
    by_cases b : j = i <;> simp [Matrix.mulVec_diagonal,e,b]
  refine ⟨V.val *ᵥ e,?_,?_⟩
  · intro z
    have q := congrArg (fun w => star V.val *ᵥ w) z
    rw [Matrix.mulVec_mulVec,V.property.1,Matrix.one_mulVec,Matrix.mulVec_zero] at q
    have b := congrFun q i
    simp [e] at b
  rw [spectral,twist_formula,Matrix.mulVec_mulVec,Matrix.mul_assoc,V.property.1,
    Matrix.mul_one,← Matrix.mulVec_mulVec,act,Matrix.mulVec_smul]

theorem companion_projector (S : Op I) (hs : IsSelfAdjoint S) (t : ℝ)
    (low : ∀ r : ℝ, r < t → ∀ x : I → ℂ, S *ᵥ x = (r:ℂ) • x → S *ᵥ x = 0) :
    ∃ P : Op I, IsSelfAdjoint P ∧ P*P = P ∧ S*P = 0 ∧ t • (1-P) ≤ S := by
  obtain ⟨V,d,e⟩ := spectral_exists S hs
  have zero (i : I) (h : d i < t) : d i = 0 := by
    obtain ⟨x,nx,act⟩ := companion_column V d i
    rw [← e] at act
    have z := low (d i) h x act
    rw [act] at z
    exact_mod_cast (smul_eq_zero.mp z).resolve_right nx
  let p : I → ℝ := fun i => if d i < t then 1 else 0
  refine ⟨spectral V p,spectral_adjoint _ _,?_,?_,?_⟩
  · have pp : p*p = p := by
      funext i
      simp only [Pi.mul_apply,p]
      split <;> simp
    rw [spectral_mul,pp]
  · have dp : d*p = 0 := by
      funext i
      simp only [Pi.mul_apply,Pi.zero_apply,p]
      split
      · rename_i h
        rw [zero i h,zero_mul]
      rw [mul_zero]
    rw [e,spectral_mul,dp,spectral_zero]
  rw [e,← spectral_one V,spectral_sub,spectral_smul,spectral_le]
  intro i
  simp only [Pi.smul_apply,Pi.sub_apply,Pi.one_apply,smul_eq_mul,p]
  split
  · rename_i h
    rw [sub_self,mul_zero,zero i h]
  rename_i h
  rw [sub_zero,mul_one]
  exact le_of_not_gt h

theorem companion_gap [Nonempty I] (W : WilsonFrame I) (safe : Safe W.H)
    (t : ℝ) (ht : 0 < t) (hi : t ≤ 1)
    (plus : ∀ w, W.chir *ᵥ w = w → t * (star w ⬝ᵥ w).re ≤ tested (ovEnergy W) w)
    (w : I → ℂ) (perp : ∀ z, W.overlap *ᵥ z = 0 → star z ⬝ᵥ w = 0) :
    t * (star w ⬝ᵥ w).re ≤ tested (ovEnergy W) w := by
  have low := companion_zero W safe t hi plus
  have modes (r : ℝ) (h : r < t) (x : I → ℂ) (e : ovEnergy W *ᵥ x = (r:ℂ) • x) :
      ovEnergy W *ᵥ x = 0 := by
    rw [ovEnergy,← Matrix.mulVec_mulVec,low r h x e,Matrix.mulVec_zero]
  obtain ⟨P,s,_,kill,bound⟩ := companion_projector (ovEnergy W)
    (IsSelfAdjoint.star_mul_self _) t modes
  have z : W.overlap *ᵥ (P *ᵥ w) = 0 :=
    low 0 ht _ (by rw [Matrix.mulVec_mulVec,kill,Matrix.zero_mulVec,Complex.ofReal_zero,zero_smul])
  have drop := perp _ z
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,show Pᴴ = P from s.star_eq] at drop
  have h := tested_mono bound w
  rw [tested_smul,tested_sub,tested_one,show tested P w = 0 by
    rw [tested,drop,Complex.zero_re],sub_zero] at h
  exact h

#print axioms companion_column
#print axioms companion_projector
#print axioms companion_gap
end Actual1655.EvenFlux
