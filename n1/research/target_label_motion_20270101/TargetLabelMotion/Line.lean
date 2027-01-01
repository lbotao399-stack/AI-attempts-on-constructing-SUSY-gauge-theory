import TargetLabelMotion.Action

/-! Positive integral powers of a single shear determine its entire complex line by polynomiality. -/

namespace TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem along (o : Ops V) (v : V) (r : V →ₗ[ℂ] ℂ) :
    ∃ P : Polynomial ℂ, ∀ z : ℂ, r (o.rot (upper z, upper z) v) = P.eval z := by
  obtain ⟨p,hp⟩ := o.polynomial v r
  simp only [hp, ite_self]
  clear hp
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C a, by simp⟩
  | add p q x y =>
    obtain ⟨P,hP⟩ := x
    obtain ⟨Q,hQ⟩ := y
    exact ⟨P+Q, by intro z; rw [map_add,hP,hQ,Polynomial.eval_add]⟩
  | mul_X p n x =>
    obtain ⟨P,hP⟩ := x
    obtain ⟨_,i,k⟩ := n
    refine ⟨P * (Polynomial.C ((1 : Matrix (Fin 2) (Fin 2) ℂ) i k) +
      if 0 = i ∧ 1 = k then Polynomial.X else 0), ?_⟩
    intro z
    rw [map_mul,hP,MvPolynomial.eval_X,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C]
    simp only [upper, SpecialLinearGroup.transvection_coe, Matrix.add_apply, Matrix.single_apply]
    split_ifs <;> simp_all

theorem complex_line {o : Ops V} {o' : Ops (Field → ℂ)} {j : (Field → ℂ) →ₗ[ℂ] V}
    (h : respects o o' j (upper 1,upper 1)) (z : ℂ) : respects o o' j (upper z,upper z) := by
  intro v
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro r
  rw [map_sub,sub_eq_zero]
  obtain ⟨p,hp⟩ := along o' v (r.comp j)
  obtain ⟨q,hq⟩ := along o (j v) r
  have eq : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
    rintro _ ⟨n,rfl⟩
    show p.eval (n:ℂ) = q.eval (n:ℂ)
    rw [← hp, ← hq, LinearMap.comp_apply, h.natural n v]
  exact (hp z).trans ((congrArg (Polynomial.eval z) eq).trans (hq z).symm)

end
end TargetLabelMotion

#print axioms TargetLabelMotion.along
#print axioms TargetLabelMotion.complex_line
