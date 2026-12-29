import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.Rays
set_option maxHeartbeats 1000000

/-!
One generator on one occurrence. Half turns about the three
coordinate axes, together with the identity, have zero average
in the adjoint representation. The same class action fixes both
sides of the projection. The occurrence is never averaged as
an independent link.
-/

def halfX (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (v.1, -v.2.1, -v.2.2)

def halfY (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (-v.1, v.2.1, -v.2.2)

def halfZ (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (-v.1, -v.2.1, v.2.2)

theorem half_turns (v : ℝ × ℝ × ℝ) : v + halfX v + halfY v + halfZ v = 0 := by
  ext <;> simp only [halfX, halfY, halfZ, Prod.fst_add, Prod.snd_add, Prod.fst_zero,
    Prod.snd_zero] <;> ring

variable {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup E] [Module ℝ E]

theorem rotate_sandwich (P U D : Module.End ℝ E) (J : V →ₗ[ℝ] Module.End ℝ E)
    (v w : V) (hL : ∀ x, P (U x) = P x) (hR : ∀ x, D (P x) = P x)
    (cov : ∀ x, J w x = U (J v (D x))) (x : E) :
    P (J w (P x)) = P (J v (P x)) := by
  rw [cov, hR, hL]

theorem marked_zero (P : Module.End ℝ E) (J : V →ₗ[ℝ] Module.End ℝ E)
    (v x y z : V) (h : v + x + y + z = 0)
    (hx : ∀ a, P (J x (P a)) = P (J v (P a)))
    (hy : ∀ a, P (J y (P a)) = P (J v (P a)))
    (hz : ∀ a, P (J z (P a)) = P (J v (P a)))
    (a : E) : P (J v (P a)) = 0 := by
  have zero : P (J (v + x + y + z) (P a)) = 0 := by simp [h]
  simp only [map_add, LinearMap.add_apply, hx, hy, hz] at zero
  have e : (4 : ℝ) • P (J v (P a)) = 0 := by
    rw [show (4 : ℝ) = 1 + 1 + 1 + 1 by norm_num]
    simpa only [add_smul, one_smul] using zero
  exact (smul_eq_zero.mp e).resolve_left (by norm_num)

theorem through_mark (P L R : Module.End ℝ E) (Z : Module.End ℝ E)
    (hL : ∀ x, P (L x) = P x) (hR : ∀ x, R (P x) = P x)
    (empty : ∀ x, P (Z (P x)) = 0) (x : E) :
    P (L (Z (R (P x)))) = 0 := by
  rw [hR, hL, empty]

#print axioms Overlap.Rays.halfX
#print axioms Overlap.Rays.halfY
#print axioms Overlap.Rays.halfZ
#print axioms Overlap.Rays.half_turns
#print axioms Overlap.Rays.rotate_sandwich
#print axioms Overlap.Rays.marked_zero
#print axioms Overlap.Rays.through_mark

end Overlap.Rays
