import SelectedSector.Interpolation

/-! Rank of the observable rows. Even a nonlinear rule based on a
fixed list must distinguish their common kernel. A shorter list admits
two different readings of the physical tensor with the same samples. -/
noncomputable section
open Set
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {I D : Type} [AddCommGroup D] [Module ℂ D]
    [FiniteDimensional ℂ D] {r : I → D →ₗ[ℂ] ℂ}

omit [FiniteDimensional ℂ D] in
theorem sampling_lower {n : ℕ} (s : Fin n → I)
    (h : ∀ x : D, (∀ j, r (s j) x = 0) → ∀ i, r i x = 0) :
    Module.finrank ℂ (Submodule.span ℂ (range r)) ≤ n := by
  let A := LinearMap.pi (fun j => r (s j))
  obtain ⟨L,e⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨T,hT⟩ := L.exists_extend
  have he (x : D) : A (T (A x)) = A x := by
    have h₁ : T (A x) = L (A.rangeRestrict x) := LinearMap.congr_fun hT (A.rangeRestrict x)
    rw [h₁]
    exact congrArg Subtype.val (LinearMap.congr_fun e (A.rangeRestrict x))
  have bound : Submodule.span ℂ (range r) ≤ LinearMap.range A.dualMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    refine ⟨(r i).comp T,?_⟩
    ext x
    have e₁ : A (T (A x) - x) = 0 := by rw [map_sub,he,sub_self]
    change r i (T (A x)) = r i x
    exact sub_eq_zero.mp (by rw [← map_sub]; exact h _ (fun j => congrFun e₁ j) i)
  apply (Submodule.finrank_mono bound).trans
  apply A.dualMap.finrank_range_le.trans
  rw [Module.finrank_eq_card_basis (Pi.basisFun ℂ (Fin n)).dualBasis,Fintype.card_fin]

theorem sampling_upper (r : I → D →ₗ[ℂ] ℂ) :
    Module.finrank ℂ (Submodule.span ℂ (range r)) ≤ Module.finrank ℂ D := by
  apply (Submodule.finrank_le _).trans
  change Module.finrank ℂ (Module.Dual ℂ D) ≤ _
  rw [Module.finrank_eq_card_basis (Module.finBasis ℂ D).dualBasis,Fintype.card_fin]

omit [FiniteDimensional ℂ D] in
theorem sampling_counterexample {n : ℕ} (s : Fin n → I)
    (h : n < Module.finrank ℂ (Submodule.span ℂ (range r))) :
    ∃ x : D, (∀ j, r (s j) x = 0) ∧ ∃ i, r i x ≠ 0 := by
  by_contra! hg
  exact (not_le_of_gt h) (sampling_lower s hg)

theorem sampling_sharp (r : I → D →ₗ[ℂ] ℂ) :
    ∃ a : Interpolation r, a.m ≤ Module.finrank ℂ D ∧
      ∀ n < a.m, ∀ s : Fin n → I, ∃ x : D, (∀ j, r (s j) x = 0) ∧ ∃ i, r i x ≠ 0 := by
  obtain ⟨a,ha⟩ := sharp_exists r
  refine ⟨a,ha.le.trans (sampling_upper r),?_⟩
  rw [ha]
  exact fun n hn s => sampling_counterexample s hn

#print axioms XuGap.SelectedSector.sampling_lower
#print axioms XuGap.SelectedSector.sampling_upper
#print axioms XuGap.SelectedSector.sampling_counterexample
#print axioms XuGap.SelectedSector.sampling_sharp
end XuGap.SelectedSector
