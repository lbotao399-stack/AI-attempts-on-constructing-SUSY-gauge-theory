import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Complex.Basic
namespace OriginalQuarter
open scoped DirectSum BigOperators
noncomputable section
variable {ι G Vars : Type*} [Monoid G]
  (M : ι→Type*) [∀i,AddCommGroup (M i)] [∀i,Module ℂ (M i)]

/-- Put the actual finite coefficient block representations together in the
algebraic (not completed) direct sum. -/
def blockRot (ρ : ∀i,G→*Module.End ℂ (M i)) : G→*Module.End ℂ (⨁ i,M i) where
  toFun g := DirectSum.lmap (fun i=>ρ i g)
  map_one' := by
    apply LinearMap.ext
    intro x
    ext i
    simp [DirectSum.lmap_apply]
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    ext i
    simp [DirectSum.lmap_apply,map_mul,Module.End.mul_apply]

theorem blockRot_apply (ρ : ∀i,G→*Module.End ℂ (M i)) (g : G)
    (x : ⨁i,M i) (i : ι) : blockRot M ρ g x i=ρ i g (x i) := rfl

theorem blockRot_inclusion [DecidableEq ι] (ρ : ∀i,G→*Module.End ℂ (M i))
    (g : G) (i : ι) (x : M i) :
    blockRot M ρ g (DirectSum.lof ℂ ι M i x)=DirectSum.lof ℂ ι M i (ρ i g x) :=
  DirectSum.lmap_lof _ _ _

/-- A chosen filtered label splitting turns the block action into a genuine
linear representation on the entire original label carrier. -/
def chosenLift {L : Type*} [AddCommGroup L] [Module ℂ L]
    (e : L≃ₗ[ℂ] (⨁i,M i)) (ρ : ∀i,G→*Module.End ℂ (M i)) : G→*Module.End ℂ L where
  toFun g := e.symm.toLinearMap.comp ((blockRot M ρ g).comp e.toLinearMap)
  map_one' := by
    apply LinearMap.ext
    intro x
    simp
  map_mul' g h := by
    apply LinearMap.ext
    intro x
    simp [map_mul,Module.End.mul_apply]

theorem chosenLift_read {L : Type*} [AddCommGroup L] [Module ℂ L]
    (e : L≃ₗ[ℂ] (⨁i,M i)) (ρ : ∀i,G→*Module.End ℂ (M i))
    (g : G) (x : L) (i : ι) :
    e (chosenLift M e ρ g x) i=ρ i g (e x i) := by
  change e (e.symm (blockRot M ρ g (e x))) i=_
  rw [LinearEquiv.apply_symm_apply,blockRot_apply]

/-- The exact `rot_dim` condition for the actual chosen filtered lift. -/
theorem chosenLift_rot_dim {L : Type*} [AddCommGroup L] [Module ℂ L]
    (e : L≃ₗ[ℂ] (⨁i,M i)) (ρ : ∀i,G→*Module.End ℂ (M i))
    (A : ℕ→Submodule ℂ L) (w : ι→ℕ)
    (hf : ∀ n x,x∈A n ↔ ∀ i,n<w i→e x i=0) :
    ∀ g n x,x∈A n→chosenLift M e ρ g x∈A n := by
  intro g n x hx
  apply (hf n _).mpr
  intro i hi
  rw [chosenLift_read,(hf n x).mp hx i hi,map_zero]

/-- Every algebraic label has finite support. Thus if each coordinate block
has polynomial matrix coefficients in the chosen group coordinates, then
every complex linear functional on the WHOLE label space does too. -/
theorem blockRot_poly (ρ : ∀i,G→*Module.End ℂ (M i)) (entries : G→Vars→ℂ)
    (hp : ∀i (x : M i) (ℓ : M i→ₗ[ℂ] ℂ), ∃p : MvPolynomial Vars ℂ,
      ∀g,ℓ (ρ i g x)=MvPolynomial.eval (entries g) p)
    (x : ⨁i,M i) (ℓ : (⨁i,M i)→ₗ[ℂ] ℂ) : ∃p : MvPolynomial Vars ℂ,
      ∀g,ℓ (blockRot M ρ g x)=MvPolynomial.eval (entries g) p := by
  classical
  choose p hp' using fun i=>hp i (x i) (ℓ.comp (DirectSum.lof ℂ ι M i))
  refine ⟨∑i∈x.support,p i,?_⟩
  intro g
  have hx : (∑i∈x.support,DirectSum.lof ℂ ι M i (x i))=x := by
    simp only [DirectSum.lof_eq_of]
    exact DirectSum.sum_support_of x
  calc
    _ = ℓ (blockRot M ρ g (∑i∈x.support,DirectSum.lof ℂ ι M i (x i))) := by rw [hx]
    _ = ∑i∈x.support,ℓ (DirectSum.lof ℂ ι M i (ρ i g (x i))) := by
      simp only [map_sum,blockRot_inclusion]
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      exact hp' i g

theorem chosenLift_rot_poly {L : Type*} [AddCommGroup L] [Module ℂ L]
    (e : L≃ₗ[ℂ] (⨁i,M i)) (ρ : ∀i,G→*Module.End ℂ (M i)) (entries : G→Vars→ℂ)
    (hp : ∀i (x : M i) (ℓ : M i→ₗ[ℂ] ℂ), ∃p : MvPolynomial Vars ℂ,
      ∀g,ℓ (ρ i g x)=MvPolynomial.eval (entries g) p)
    (x : L) (ℓ : L→ₗ[ℂ] ℂ) : ∃p : MvPolynomial Vars ℂ,
      ∀g,ℓ (chosenLift M e ρ g x)=MvPolynomial.eval (entries g) p := by
  exact blockRot_poly M ρ entries hp (e x) (ℓ.comp e.symm.toLinearMap)

/-- Exact central parity on every label, including chosen odd null blocks.
The physical quotient blocks get their central sign from the actual finite
lift theorem; the even null blocks are trivial and the odd null blocks
are assigned spinor copies, NOT trivial action. -/
theorem chosenLift_central_parity {L : Type*} [AddCommGroup L] [Module ℂ L]
    (e : L≃ₗ[ℂ] (⨁i,M i)) (ρ : ∀i,G→*Module.End ℂ (M i)) (z : G)
    (sgn : ι→ℂ) (par : Module.End ℂ L)
    (hρ : ∀i x,ρ i z x=sgn i • x)
    (hpar : ∀x i,e (par x) i=sgn i • e x i) : chosenLift M e ρ z=par := by
  apply LinearMap.ext
  intro x
  apply e.injective
  ext i
  rw [chosenLift_read,hρ,hpar]

#print axioms blockRot_apply
#print axioms chosenLift_read
#print axioms chosenLift_rot_dim
#print axioms blockRot_poly
#print axioms chosenLift_rot_poly
#print axioms chosenLift_central_parity
end
end OriginalQuarter
