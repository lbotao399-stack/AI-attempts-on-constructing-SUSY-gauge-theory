import D4Bridge.SpinComplement

/-! A stable injection whose image is contained in the paired span has a retraction intertwining on that span. No equivariance of an arbitrary extension outside it is asserted. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped ComplexConjugate ENNReal Classical
variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}


variable [MeasurableSpace Λ] {B : SpinKinematics Z.action} {m n : ℕ} {A : Λ →* Module.End ℂ V}
theorem pair_alternative {E : BiSpin m n →ₗ[ℂ] V} (h : pairLaw B A E)
    {U : Submodule ℂ V} (hu : spinStable A U) :
    LinearMap.range E ≤ U ∨ Disjoint (LinearMap.range E) U := by
  by_cases hl : LinearMap.range E ≤ U
  · exact Or.inl hl
  right
  apply Submodule.disjoint_def.mpr
  rintro _ ⟨x,rfl⟩ hx
  by_cases hz : x = 0
  · rw [hz,map_zero]
  exact (hl (pair_simple h hu hz hx)).elim

theorem pair_complement (B : SpinKinematics Z.action) {U : Submodule ℂ V}
    (hu : spinStable A U) :
    ∃ W : Submodule ℂ V, spinStable A W ∧ Disjoint U W ∧ pairHull B A ≤ U ⊔ W := by
  obtain ⟨W,hw,hd,hmax⟩ := spin_maximal A U
  refine ⟨W,hw,hd,Submodule.span_le.mpr ?_⟩
  rintro v ⟨m,n,E,h,hv⟩
  rcases pair_alternative h (spin_sup hu hw) with hs | hs
  · exact hs hv
  have he : W ⊔ LinearMap.range E ≤ W :=
    hmax _ (spin_sup hw (pair_stable h)) (spin_disjoint_add hd hs) le_sup_left
  have hr : LinearMap.range E ≤ W := le_trans le_sup_right he
  exact (show W ≤ U ⊔ W from le_sup_right) (hr hv)

variable {X : Type} [AddCommGroup X] [Module ℂ X] {D : Λ →* Module.End ℂ X}

theorem hull_projection (B : SpinKinematics Z.action) {j : X →ₗ[ℂ] V}
    (hj : Function.Injective j) (ht : ∀ g x, A g (j x) = j (D g x)) :
    ∃ p : V →ₗ[ℂ] X, (∀ x, p (j x) = x) ∧
      ∀ g, ∀ v ∈ pairHull B A, p (A g v) = D g (p v) := by
  have hu : spinStable A (LinearMap.range j) := by
    rintro g _ ⟨x,rfl⟩
    exact ⟨_,(ht g x).symm⟩
  obtain ⟨W,hw,hd,hc⟩ := pair_complement B hu
  obtain ⟨p,hp,hz⟩ := spin_retract hj hd
  refine ⟨p,hp,?_⟩
  intro g v hv
  obtain ⟨_,⟨x,rfl⟩,w,h,rfl⟩ := Submodule.mem_sup.mp (hc hv)
  rw [map_add,ht,map_add,map_add,hp,hp,hz _ h,hz _ (hw _ _ h),add_zero,add_zero]

theorem hull_transfer {j : X →ₗ[ℂ] V} (hj : Function.Injective j)
    (ht : ∀ g x, A g (j x) = j (D g x)) {x : X} (hx : j x ∈ pairHull B A) :
    x ∈ pairHull B D := by
  obtain ⟨p,hp,he⟩ := hull_projection B hj ht
  have hl : pairHull B A ≤ (pairHull B D).comap p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m,n,E,h,⟨u,rfl⟩⟩
    have hb : pairLaw B D (p.comp E) := by
      intro g a b
      rw [LinearMap.comp_apply,LinearMap.comp_apply,← he g _ (pair_subset h
        (LinearMap.mem_range_self E _)), h g a b]
    exact pair_subset hb (LinearMap.mem_range_self (p.comp E) u)
  exact hp x ▸ (show p (j x) ∈ pairHull B D from hl hx)

#print axioms XuGap.NativeSchwartz.pair_alternative
#print axioms XuGap.NativeSchwartz.pair_complement
#print axioms XuGap.NativeSchwartz.hull_projection
#print axioms XuGap.NativeSchwartz.hull_transfer
end XuGap.NativeSchwartz
