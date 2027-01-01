import TargetBareDifferences.Identities

/-! The signs follow from linearity before the derivative moves. No presumed superalgebra or pointwise equation is used. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology TargetProductBridge
open scoped SchwartzMap ComplexConjugate
variable {V : Type} [AddCommGroup V] [Module ℂ V] {W' : Word V → ℂ} {d : Fin 4 → V →ₗ[ℂ] V}
open Complex

theorem conservation_iff (lin : slotLinear W') (hm : moves W' d)
    (M : Submodule ℂ V) (j : (Field → ℂ) →ₗ[ℂ] V) (z y : ℂ) :
    (∀ α, NullOn W' M (∑ μ, (if μ = 3 then I else 1 : ℂ) • d μ (j (current z y μ α)))) ↔
    currentTest W' M j z y := by
  have key (α : Fin 4) (a b : Word V) (t : Test) (h : Disjoined (a ++ (0,t) :: b)) :
      W' (a ++ (∑ μ, (if μ = 3 then I else 1 : ℂ) • d μ (j (current z y μ α)),t) :: b) =
      -(∑ μ, (if μ = 3 then I else 1 : ℂ) *
        W' (a ++ (j (current z y μ α),diffTest μ t) :: b)) := by
    obtain ⟨L,e⟩ := lin _ _ _ _ h
    rw [← e]
    simp only [map_sum, map_smul, evaluate_move hm h e, smul_eq_mul, mul_neg,
      Finset.sum_neg_distrib]
  constructor
  · intro c α a b t ha ht
    exact neg_eq_zero.mp ((key α a b t ht).symm.trans (c α a b t ha (same_place ht _)))
  · intro c α a b t ha ht
    have h := same_place ht 0
    rw [key α a b t h, c α a b t ha h, neg_zero]

theorem antisymmetric_iff (lin : slotLinear W') (hm : moves W' d)
    (M : Submodule ℂ V) (T : Fin 4 → Fin 4 → V) (R : Fin 4 → V) :
    (∀ μ ν, NullOn W' M (T μ ν - T ν μ - ∑ ρ, ∑ σ, orientation μ ν ρ σ • d ρ (R σ))) ↔
    skewTest W' M T R := by
  have key (μ ν : Fin 4) (a b : Word V) (t : Test) (h : Disjoined (a ++ (0,t) :: b)) :
      W' (a ++ (T μ ν - T ν μ - ∑ ρ, ∑ σ, orientation μ ν ρ σ • d ρ (R σ),t) :: b) =
      W' (a ++ (T μ ν - T ν μ,t) :: b) +
        ∑ ρ, ∑ σ, orientation μ ν ρ σ * W' (a ++ (R σ,diffTest ρ t) :: b) := by
    obtain ⟨L,e⟩ := lin _ _ _ _ h
    rw [← e,map_sub,e]
    simp only [map_sum, map_smul, evaluate_move hm h e, smul_eq_mul, mul_neg,
      Finset.sum_neg_distrib, sub_neg_eq_add]
  constructor
  · intro c μ ν a b t ha ht
    exact (key μ ν a b t ht).symm.trans (c μ ν a b t ha (same_place ht _))
  · intro c μ ν a b t ha ht
    have h := same_place ht 0
    exact (key μ ν a b t h).trans (c μ ν a b t ha h)

theorem algebra_iff (lin : slotLinear W') (hm : moves W' d)
    (M : Submodule ℂ V) (δ δstar : Fin 2 → V →ₗ[ℂ] V) :
    AlgebraOn W' M d δ δstar ↔ mixedTest W' M δ δstar ∧
      ∀ α β (a b : Word V) (v : V) (t : Test), LabelsIn M (a ++ (v,t) :: b) →
        Disjoined (a ++ (v,t) :: b) →
        W' (a ++ (δ α (δ β v) + δ β (δ α v),t) :: b) = 0 := by
  have key (α β : Fin 2) (a b : Word V) (v : V) (t : Test)
      (h : Disjoined (a ++ (v,t) :: b)) :
      W' (a ++ (δ α (δstar β v) + δstar β (δ α v) -
        (2:ℂ) • ∑ μ, (sigma μ α β * if μ = 3 then 1 else -I) • d μ v,t) :: b) =
      W' (a ++ (δ α (δstar β v) + δstar β (δ α v),t) :: b) +
        (2:ℂ) * ∑ μ, (sigma μ α β * if μ = 3 then 1 else -I) *
          W' (a ++ (v,diffTest μ t) :: b) := by
    obtain ⟨L,e⟩ := lin _ _ _ _ h
    rw [← e,map_sub,e]
    simp only [map_sum, map_smul, evaluate_move hm h e, smul_eq_mul, mul_neg,
      Finset.sum_neg_distrib, sub_neg_eq_add]
  exact ⟨fun A => ⟨fun α β a b v t ha h =>
    (key α β a b v t h).symm.trans (A.mixed α β a b v t ha h),A.zero⟩,
    fun ⟨mix,z⟩ => ⟨fun α β a b v t ha h =>
      (key α β a b v t h).trans (mix α β a b v t ha h),z⟩⟩

end
end TargetBareDifferences

#print axioms TargetBareDifferences.conservation_iff
#print axioms TargetBareDifferences.antisymmetric_iff
#print axioms TargetBareDifferences.algebra_iff
