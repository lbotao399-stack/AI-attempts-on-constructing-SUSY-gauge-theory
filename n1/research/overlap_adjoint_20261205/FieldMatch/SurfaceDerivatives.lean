import SurfacePlateau

/-!
# The local mixed bracket already generates all four even derivatives
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400
variable {R : Type*} [Ring R] [Algebra ℂ R] {σ : R →ₐ[ℂ] R} {T U : ℕ → R}
    {E : Set R} {P : R}

def surfaceCompatible (σ : R →ₐ[ℂ] R) (L : Subalgebra ℂ R) : Submodule ℂ R where
  carrier := {B | ∀ X ∈ L, gradedAction B false X ∈ L ∧
    σ (gradedAction B false X) = gradedAction B false (σ X)}
  zero_mem' := by
    intro X _
    simp only [gradedAction_even,zero_mul,mul_zero,sub_zero,map_zero]
    exact ⟨L.zero_mem,trivial⟩
  add_mem' := by
    intro A B a b X hX
    have f (Y : R) : gradedAction (A+B) false Y =
        gradedAction A false Y + gradedAction B false Y := by
      simp only [gradedAction_even,add_mul,mul_add]
      abel
    rw [f,f,map_add,(a X hX).2,(b X hX).2]
    exact ⟨L.add_mem (a X hX).1 (b X hX).1,rfl⟩
  smul_mem' := by
    intro z A a X hX
    rw [gradedAction_scalar,gradedAction_scalar,map_smul,(a X hX).2]
    exact ⟨L.smul_mem (a X hX).1 z,rfl⟩

theorem surface_flat (h : zeroAction (AlgHom.id ℂ R) (fun n => T n - P) E)
    {X : R} (hX : X ∈ Algebra.adjoin ℂ E) :
    ∀ᶠ n in atTop, gradedAction (T n) false X = gradedAction P false X := by
  filter_upwards [zero_algebra h hX] with n hn
  change (T n - P) * X - X * (T n - P) = 0 at hn
  rw [sub_mul,mul_sub] at hn
  rw [gradedAction_even,gradedAction_even]
  exact sub_eq_zero.mp (by convert hn using 1; abel)

theorem surface_compatible (r : ∀ X ∈ Algebra.adjoin ℂ E, σ X ∈ Algebra.adjoin ℂ E)
    (a : ∀ n, σ (T n) = -T n) (b : ∀ n, σ (U n) = -U n)
    (ta : ∀ n, T n ∈ Algebra.adjoin ℂ E) (ub : ∀ n, U n ∈ Algebra.adjoin ℂ E)
    (h : zeroAction (AlgHom.id ℂ R) (fun n => T n * U n + U n * T n - P) E) :
    P ∈ surfaceCompatible σ (Algebra.adjoin ℂ E) := by
  intro X hX
  let V := fun n => T n * U n + U n * T n
  let L := Algebra.adjoin ℂ E
  have e (n) : σ (V n) = V n := by simp only [V,map_add,map_mul,a,b,neg_mul_neg]
  have v (n) : V n ∈ L :=
    L.add_mem (L.mul_mem (ta n) (ub n)) (L.mul_mem (ub n) (ta n))
  have d := surface_flat (T := V) (P := P) h hX
  have f := surface_flat (T := V) (P := P) h (r X hX)
  obtain ⟨n,hn,kn⟩ := (d.and f).exists
  rw [← hn,← kn,gradedAction_even,gradedAction_even,map_sub,map_mul,map_mul,e]
  exact ⟨L.sub_mem (L.mul_mem (v n) hX) (L.mul_mem hX (v n)),rfl⟩

theorem compatible_frame (L : Submodule ℂ R) (f : Fin 4 → R)
    (h : ∀ i j, (2:ℂ) • D1.spin f (i,j) ∈ L) (μ : Fin 4) : f μ ∈ L := by
  have t (i j) : D1.spin f (i,j) ∈ L := by
    simpa only [smul_smul,inv_mul_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0),one_smul] using
      L.smul_mem (2:ℂ)⁻¹ (h i j)
  rw [← D1.cart_spin f μ]
  unfold D1.cart
  split_ifs <;> apply L.smul_mem <;> first
    | exact L.add_mem (t _ _) (t _ _)
    | exact L.sub_mem (t _ _) (t _ _)

theorem surface_commutes {X : R}
    (k : σ (gradedAction P false X) = gradedAction P false (σ X)) (T : R) :
    gradedAction P false (surfaceAction σ T X) - surfaceAction σ T (gradedAction P false X) =
      surfaceAction σ (P * T - T * P) X := by
  rw [surface_apply,surface_apply,k,surface_apply,gradedAction_even,gradedAction_even,
    gradedAction_even]
  noncomm_ring

#print axioms XuGap.EnergyUnits.surface_flat
#print axioms XuGap.EnergyUnits.surface_compatible
#print axioms XuGap.EnergyUnits.compatible_frame
#print axioms XuGap.EnergyUnits.surface_commutes

end EnergyUnits
end XuGap
