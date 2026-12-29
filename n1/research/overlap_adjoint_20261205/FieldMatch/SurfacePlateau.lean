import SurfaceGrading

/-!
# Propagating stabilized graded brackets from letters to the full algebra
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

def stableAction (σ : R →ₐ[ℂ] R) (T : ℕ → R) (X : R) : Prop :=
  ∃ Y, ∀ᶠ n in atTop, surfaceAction σ (T n) X = Y

def zeroAction (σ : R →ₐ[ℂ] R) (T : ℕ → R) (E : Set R) : Prop :=
  ∀ X ∈ E, ∀ᶠ n in atTop, surfaceAction σ (T n) X = 0

theorem surface_scalar (σ : R →ₐ[ℂ] R) (T : R) (z : ℂ) :
    surfaceAction σ T (algebraMap ℂ R z) = 0 := by
  rw [surface_apply,σ.commutes,Algebra.commutes,sub_self]

theorem stable_algebra (h : ∀ X ∈ E, stableAction σ T X) {X : R}
    (hX : X ∈ Algebra.adjoin ℂ E) : stableAction σ T X := by
  induction hX using Algebra.adjoin_induction with
  | mem _ hX => exact h _ hX
  | algebraMap z => exact ⟨0,Eventually.of_forall fun _ => surface_scalar σ _ z⟩
  | add X Y _ _ a b =>
    obtain ⟨A,ha⟩ := a
    obtain ⟨B,hb⟩ := b
    refine ⟨A+B,?_⟩
    filter_upwards [ha,hb] with n hn kn
    rw [map_add,hn,kn]
  | mul X Y _ _ a b =>
    obtain ⟨A,ha⟩ := a
    obtain ⟨B,hb⟩ := b
    refine ⟨A*Y + σ X*B,?_⟩
    filter_upwards [ha,hb] with n hn kn
    rw [surface_product,hn,kn]

theorem zero_algebra (h : zeroAction σ T E) {X : R}
    (hX : X ∈ Algebra.adjoin ℂ E) : ∀ᶠ n in atTop, surfaceAction σ (T n) X = 0 := by
  induction hX using Algebra.adjoin_induction with
  | mem _ hX => exact h _ hX
  | algebraMap z => exact Eventually.of_forall fun _ => surface_scalar σ _ z
  | add X Y _ _ a b =>
    filter_upwards [a,b] with n hn kn
    rw [map_add,hn,kn,add_zero]
  | mul X Y _ _ a b =>
    filter_upwards [a,b] with n hn kn
    rw [surface_product,hn,kn,zero_mul,mul_zero,add_zero]

theorem surface_translation (σ : R →ₐ[ℂ] R) (k : σ P = P) (T X : R) :
    gradedAction P false (surfaceAction σ T X) - surfaceAction σ T (gradedAction P false X) =
      surfaceAction σ (P * T - T * P) X := by
  simp only [surface_apply,gradedAction_even,map_sub,map_mul,k]
  noncomm_ring

theorem surface_double (k : ∀ X, σ (σ X) = X)
    (a : ∀ n, σ (T n) = -T n) (b : ∀ n, σ (U n) = -U n)
    (c : zeroAction (AlgHom.id ℂ R) (fun n => T n * U n + U n * T n - P) E)
    {X : R} (hX : X ∈ Algebra.adjoin ℂ E) :
    ∀ᶠ n in atTop, surfaceAction σ (T n) (surfaceAction σ (U n) X) +
      surfaceAction σ (U n) (surfaceAction σ (T n) X) = gradedAction P false X := by
  filter_upwards [zero_algebra c hX] with n hn
  rw [surface_jacobi k (a n) (b n),gradedAction_even,gradedAction_even]
  change (T n * U n + U n * T n - P) * X - X * (T n * U n + U n * T n - P) = 0 at hn
  rw [sub_mul,mul_sub] at hn
  exact sub_eq_zero.mp (by convert hn using 1; abel)

#print axioms XuGap.EnergyUnits.surface_scalar
#print axioms XuGap.EnergyUnits.stable_algebra
#print axioms XuGap.EnergyUnits.zero_algebra
#print axioms XuGap.EnergyUnits.surface_translation
#print axioms XuGap.EnergyUnits.surface_double

end EnergyUnits
end XuGap
