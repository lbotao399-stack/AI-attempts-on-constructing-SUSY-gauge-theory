import TargetEnclosingTest.Kernel

/-! The collar costs four powers of the separation radius. Both the number of frames and the sizes of the local charts disappear before estimating the integral. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
variable {J : Type*} [Fintype J]
open MeasureTheory
def Price (J : Type*) [Fintype J] (D c B : ℝ) : Prop :=
  ∀ (A : Finset J) (x : J → E4) (a : I4) (r : ℝ) (p : 0 < r),
    ‖x‖ ≤ D*r → Cross A x r →
    ∀ (Θ : I4 → I4 → Tst →ₗ[ℂ] ℂ) (R : I4 → Tst →ₗ[ℂ] ℂ) (o : ℂ) (L : ℝ),
      0 ≤ L → Panel Θ R o x (c*r) L →
        ‖reading Θ R o (tensor A x p (direction a))‖ ≤ B * r^4 * L

theorem price (J : Type*) [Fintype J] {D c : ℝ} (d : 0 ≤ D) (v : Covers J c) (q : 0 < c) :
    ∃ B, 0 ≤ B ∧ Price J D c B := by
  obtain ⟨b,h,f⟩ := all_axes J D 0
  have nn : 0 ≤ measureFactor D := by unfold measureFactor; positivity
  refine ⟨64 * measureFactor D * b,by positivity,?_⟩
  intro A x a r p j s Θ R o L pos m
  let T := tensor A x p (direction a)
  have bound (u : Triple) : ‖entry Θ R o u (component T u)‖ ≤ L * (measureFactor D * r^4 * b) := by
    have region' : tsupport (component T u) ⊆ region D r :=
      contained (A := A) p j (direction a) u.1 u.2.1 u.2.2 []
    have t : HasCompactSupport (component T u) :=
      IsCompact.of_isClosed_subset (isCompact_closedBall _ _) (isClosed_tsupport _) region'
    have l : ∀ y, ‖component T u y‖ ≤ b := by
      intro y
      simpa only [component,T,jet,pow_zero,one_mul] using f a A x r p j u.1 u.2.1 u.2.2 [] rfl y
    exact (uniform_reading (local_to_isolated (m u)) (mul_pos q p) t (fun _ w =>
      on_collar v q p s (direction a) w)).trans
      (mul_le_mul_of_nonneg_left (footprint d p region' l) pos)
  rw [contributions]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun u _ => bound u)).trans ?_)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_mul,Nat.cast_ofNat]
  exact le_of_eq (by ring)

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.Price
#print axioms TargetEnclosingTest.price
