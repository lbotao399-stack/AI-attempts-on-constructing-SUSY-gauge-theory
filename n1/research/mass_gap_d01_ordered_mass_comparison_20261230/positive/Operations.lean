import PositiveMass.Box

/-! Bilinear maps, coefficients and bounds for linear readings. -/
noncomputable section
namespace PositiveMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
variable {V W T : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable [AddCommGroup T] [Module ℂ T] {s t : Set V}

theorem Box.bilin {u : Set W} (hs : Box s) (hu : Box u) (f : V →ₗ[ℂ] W →ₗ[ℂ] T) :
    Box (Set.image2 (fun v w => f v w) s u) := by
  obtain ⟨ι,hι,x,hx⟩ := hs
  obtain ⟨κ,hκ,y,hy⟩ := hu
  refine ⟨ι × κ,inferInstance,fun i => f (x i.1) (y i.2),?_⟩
  rintro L _ ⟨v,hv,w,hw,rfl⟩
  rw [Fintype.sum_prod_type]
  refine (hx (L.comp (f.flip w)) v hv).trans ?_
  exact Finset.sum_le_sum fun i _ => hy (L.comp (f (x i))) w hw

theorem Box.mul {A : Type} [Ring A] [Algebra ℂ A] {r q : Set A} (hr : Box r) (hq : Box q) :
    Box (Set.image2 (· * ·) r q) :=
  hr.bilin hq (LinearMap.mul ℂ A)

theorem Box.scale {r : Set ℂ} (hr : Box r) (hs : Box s) : Box (Set.image2 (· • ·) r s) :=
  hr.bilin hs (LinearMap.lsmul ℂ V)

theorem disk (B : ℝ) : Box {z : ℂ | ‖z‖ ≤ B} := by
  refine ⟨Unit,inferInstance,fun _ => (B : ℂ) • (1 : ℂ),?_⟩
  intro L z hz
  change ‖z‖ ≤ B at hz
  rw [show L z = z • L 1 by rw [← map_smul, smul_eq_mul, mul_one], norm_smul]
  simpa only [Fintype.sum_unique, map_smul, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg ((norm_nonneg z).trans hz)] using
    (mul_le_mul_of_nonneg_right hz (norm_nonneg (L 1)))

theorem Box.upper (hs : Box s) (L : V →ₗ[ℂ] ℂ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v ∈ s, ‖L v‖ ≤ B := by
  obtain ⟨ι,hι,x,hx⟩ := hs
  exact ⟨_, Finset.sum_nonneg fun _ _ => norm_nonneg _, hx L⟩

#print axioms PositiveMass.Box.bilin
#print axioms PositiveMass.Box.mul
#print axioms PositiveMass.Box.scale
#print axioms PositiveMass.disk
#print axioms PositiveMass.Box.upper

end PositiveMass
end
