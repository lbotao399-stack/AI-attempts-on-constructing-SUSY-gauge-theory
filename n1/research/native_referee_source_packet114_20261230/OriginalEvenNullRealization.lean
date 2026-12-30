import OriginalFilteredLiftReceiver
import OriginalOddNullSpinorBlock
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Group.Nat.Even
namespace OriginalQuarter
open scoped DirectSum
noncomputable section
/-- The irreducible free odd rank is even: the two SU(2) highest weights
have opposite parity, so at least one dimension factor is even. -/
theorem odd_irrep_dimension_even (a b : ℕ) (h : ¬ Even (a+b)) :
    Even ((a+1)*(b+1)) := by
  rw [Nat.even_mul,Nat.even_add_one,Nat.even_add_one]
  by_cases ha : Even a
  · right
    intro hb
    exact h (Nat.even_add.mpr ⟨fun _=>hb,fun _=>ha⟩)
  · exact Or.inl ha

/-- Any finite-dimensional complex vector space of even dimension admits
coordinates in actual two-component spinor pairs. -/
theorem pair_coordinates_of_even_dim (W : Type*) [AddCommGroup W] [Module ℂ W]
    [Module.Finite ℂ W] (h : Even (Module.finrank ℂ W)) :
    ∃k : ℕ, Nonempty (W ≃ₗ[ℂ] (⨁_ : Fin k,Weyl)) := by
  classical
  obtain ⟨k,hk⟩ := h
  let j : Fin (Module.finrank ℂ W) ≃ Fin k × Fin 2 :=
    Fintype.equivOfCardEq (by simp [hk,Nat.mul_two])
  let ec : ((Fin (Module.finrank ℂ W)) → ℂ) ≃ₗ[ℂ] (Fin k→Weyl) :=
    { toFun := fun f i a=>f (j.symm (i,a))
      invFun := fun f i=>f (j i).1 (j i).2
      left_inv := by intro f; funext i; change f (j.symm (j i))=f i; rw [Equiv.symm_apply_apply]
      right_inv := by intro f; funext i a; simp
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨k,⟨(Module.finBasis ℂ W).equivFun.trans (ec.trans
    (DirectSum.linearEquivFunOnFintype ℂ _ _).symm)⟩⟩

local instance : Fact (Even (Fintype.card (Fin 2))) := ⟨by decide⟩
/-- Construct a genuine polynomial action with raw odd central parity on
ANY finite null increment of even complex dimension, not only a supplied
spinor coordinate chart. -/
theorem odd_null_action_exists (W : Type*) [AddCommGroup W] [Module ℂ W]
    [Module.Finite ℂ W] (h : Even (Module.finrank ℂ W)) :
    ∃ρ : Group→*Module.End ℂ W,
      (∀x,ρ (-1,-1) x= -x) ∧
      (∀x (ℓ : W→ₗ[ℂ] ℂ), ∃p : MvPolynomial Variables ℂ,
        ∀g,ℓ (ρ g x)=MvPolynomial.eval (entries g) p) := by
  classical
  obtain ⟨k,⟨e⟩⟩ := pair_coordinates_of_even_dim W h
  let M : Fin k→Type := fun _=>Weyl
  let r : ∀i : Fin k,Group→*Module.End ℂ (M i) := fun _=>standardLeft
  refine ⟨chosenLift M e r,?_,?_⟩
  · intro x
    apply e.injective
    ext i a
    rw [chosenLift_read]
    change standardLeft (-1,-1) (e x i) a=_
    rw [standardLeft_central]
    rw [map_neg]
    rfl
  · intro x ℓ
    exact chosenLift_rot_poly M e r entries (fun _=>standardLeft_poly) x ℓ
#print axioms odd_irrep_dimension_even
#print axioms pair_coordinates_of_even_dim
#print axioms odd_null_action_exists
end
end OriginalQuarter
