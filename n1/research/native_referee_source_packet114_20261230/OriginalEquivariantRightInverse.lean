import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Complex.Basic
namespace OriginalQuarter
open scoped BigOperators
noncomputable section
variable {G V W : Type*} [Group G] [Fintype G]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (a : G→*Module.End ℂ V) (b : G→*Module.End ℂ W)

/-- Reynolds average at the linear coefficient level, before inverse or
fit. Neither the normalized law nor the nonlinear fitted parameter is
averaged. -/
def actSection (g : G) (s : V→ₗ[ℂ] W) : V→ₗ[ℂ] W :=
  (b g).comp (s.comp (a g⁻¹))

omit [Fintype G] in theorem actSection_mul (g h : G) (s : V→ₗ[ℂ] W) :
    actSection a b g (actSection a b h s)=actSection a b (g*h) s := by
  ext x
  simp [actSection,mul_inv_rev,map_mul,Module.End.mul_apply]

def reynoldsSection (s : V→ₗ[ℂ] W) : V→ₗ[ℂ] W :=
  (Fintype.card G : ℂ)⁻¹ • ∑g : G, actSection a b g s

theorem reynoldsSection_equivariant (s : V→ₗ[ℂ] W) (h : G) (x : V) :
    reynoldsSection a b s (a h x)= b h (reynoldsSection a b s x) := by
  have H : actSection a b h (reynoldsSection a b s)=reynoldsSection a b s := by
    ext y
    simp only [actSection,reynoldsSection,LinearMap.comp_apply,LinearMap.smul_apply,
      LinearMap.sum_apply,map_smul,map_sum]
    congr 1
    apply Fintype.sum_equiv (Equiv.mulLeft h)
    intro g
    change b h (b g (s (a g⁻¹ (a h⁻¹ y)))) =
      b (h*g) (s (a (h*g)⁻¹ y))
    simp [mul_inv_rev,map_mul,Module.End.mul_apply]
  have Hx := congrArg (fun f : V→ₗ[ℂ] W=>f (a h x)) H
  change b h (reynoldsSection a b s (a h⁻¹ (a h x))) =
    reynoldsSection a b s (a h x) at Hx
  have ha : a h⁻¹ (a h x)=x := by
    rw [←Module.End.mul_apply,←map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
  rwa [ha,eq_comm] at Hx

/-- Every averaging term remains a section of the same actual equivariant
reading. The average therefore retains the exact normalized right
inverse, including fixed lower-zero rows encoded in the read. -/
theorem reynoldsSection_right_inverse (p : W→ₗ[ℂ] V)
    (hp : ∀g y,p (b g y)=a g (p y)) (s : V→ₗ[ℂ] W)
    (hs : ∀x,p (s x)=x) (x : V) :
    p (reynoldsSection a b s x)=x := by
  have he : ∀g,p (actSection a b g s x)=x := by
    intro g
    simp only [actSection,LinearMap.comp_apply,hp,hs]
    rw [←Module.End.mul_apply,←map_mul,mul_inv_cancel,map_one,Module.End.one_apply]
  simp only [reynoldsSection,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,he,
    Finset.sum_const,Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
  rw [inv_mul_cancel₀,one_smul]
  exact_mod_cast Fintype.card_ne_zero

omit [Fintype G] in
/-- The exact unique inverse of an equivariant reading is equivariant.
This is the inverse AFTER the preceding coefficient construction. -/
theorem equivariant_inverse (e : V≃ₗ[ℂ] W)
    (h : ∀g x,e (a g x)=b g (e x)) (g : G) (y : W) :
    e.symm (b g y)=a g (e.symm y) := by
  apply e.injective
  rw [LinearEquiv.apply_symm_apply,h,LinearEquiv.apply_symm_apply]
#print axioms actSection_mul
#print axioms reynoldsSection_equivariant
#print axioms reynoldsSection_right_inverse
#print axioms equivariant_inverse
end
end OriginalQuarter
