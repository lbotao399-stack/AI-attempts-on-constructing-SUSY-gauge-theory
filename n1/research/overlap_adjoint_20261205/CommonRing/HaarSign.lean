import CommonRing.ProjectedWard

/-! An almost everywhere zero matrix coefficient of a finite representation is zero on every group element. Only left invariance is used. -/
noncomputable section
open Filter Topology Set MeasureTheory
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 1600000

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [MeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem translates_zero (L : G → E →ₗ[ℝ] ℝ) (x : G → E)
    (f : G → ℝ) (hf : ∀ᵐ g ∂μ, f g = 0) (move : ∀ g k, L g (x k) = f (g*k)) :
    ∀ g, f g = 0 := by
  obtain ⟨B,hB,hs,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (range L)
  have hall : ∀ᵐ k ∂μ, ∀ i, B i (x k) = 0 := by
    rw [ae_all_iff]
    intro i
    obtain ⟨g,hg⟩ := hB i
    simp_rw [← hg,move]
    exact (eventually_mul_left_iff μ g (p := fun y => f y = 0)).mpr hf
  obtain ⟨k,hk⟩ := hall.exists
  let ev : (E →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => f (x k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hsub : Submodule.span ℝ (range L) ≤ LinearMap.ker ev := by
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact LinearMap.mem_ker.mpr (hk i)
  intro g
  have h : L (g*k⁻¹) (x k) = 0 := LinearMap.mem_ker.mp (hsub
    (Submodule.subset_span ⟨g*k⁻¹,rfl⟩))
  rwa [move,inv_mul_cancel_right] at h

#print axioms XuGap.NativeSchwartz.translates_zero
end XuGap.NativeSchwartz
