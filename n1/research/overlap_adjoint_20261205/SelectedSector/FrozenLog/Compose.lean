import FrozenLog.Jets

/-! A fixed smooth function with bounded derivatives at the evaluation point costs at most one factorial. The inner speed needs no bound on its constant term. -/
namespace XuGap.FrozenLog
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open PatchGap (rot coord)
open HeldChart (link lie logarithm)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff

variable {a b : Fin 3 → ℝ} {c t : ℝ}

open HeldChart (speed)
open WickJets (priced)
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : ℕ} {x : E} {A B D P Q : ℝ} {f : E → F} {g : E → G}

theorem compose {r : F → G} (v : speed K x t D f) (lt : t ≤ 1) (hd : 0 ≤ D)
    (h : ContDiff ℝ ∞ r) (hp : 0 ≤ P)
    (a : ∀ i ≤ K, ‖iteratedFDeriv ℝ i r (f x)‖ ≤ P) :
    priced K x D ((K.factorial:ℝ)*P) (r ∘ f) := by
  have h₀ : ContDiff ℝ K r := h.of_le (WithTop.coe_le_coe.mpr
    (show (K:ℕ∞) ≤ ⊤ from le_top))
  refine ⟨h₀.comp v.1,fun j hj => ?_⟩
  have k : (j : WithTop ℕ∞) ≤ K := by exact_mod_cast hj
  refine (norm_iteratedFDeriv_comp_le h₀ v.1 k x (fun i hi => a i (hi.trans hj))
    (fun i lo hi => (v.2 i lo (hi.trans hj)).trans
      (mul_le_of_le_one_left (pow_nonneg hd _) lt))).trans ?_
  rw [mul_comm _ (D^j)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hj)) hp) (pow_nonneg hd _)

theorem physical_speed (ht : 0 < t) (lt : t ≤ 1) (hd : 0 ≤ D)
    (v : speed K x 1 D f) : speed K x t (D/t) f := by
  refine ⟨v.1,fun i lo hi => (v.2 i lo hi).trans ?_⟩
  rw [one_mul,div_pow,← mul_div_assoc,le_div_iff₀ (pow_pos ht i),mul_comm t]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one ht.le lt (by omega)) (pow_nonneg hd _)

theorem static (x : E) (z : F) (ht : 0 ≤ t) (hd : 0 ≤ D) : speed K x t D (fun _ => z) := by
  refine ⟨contDiff_const,fun i hi _ => ?_⟩
  rw [iteratedFDeriv_const_of_ne (by omega : i ≠ 0),Pi.zero_apply,norm_zero]
  positivity

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.compose
#print axioms XuGap.FrozenLog.physical_speed
#print axioms XuGap.FrozenLog.static
