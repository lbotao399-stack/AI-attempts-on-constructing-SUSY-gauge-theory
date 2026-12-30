import LatticeGap.Checks.Bilinear

/-! Dimension three is determined by undifferentiated spin rows. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open scoped ContDiff
open LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
/-- The sum of four color actions. This is not a Haar average. -/
def four : Raw →ₗ[ℂ] Raw :=
  LinearMap.id + (turn (halfTurn 0)).toLinearMap +
    (turn (halfTurn 1)).toLinearMap + (turn (halfTurn 2)).toLinearMap

theorem four_apply (P : Raw) :
    four P = P + turn (halfTurn 0) P + turn (halfTurn 1) P + turn (halfTurn 2) P := rfl

theorem four_invariant {r : ℕ} {P : Raw} (h : P ∈ polyDim r) :
    four P = (4 : ℂ) • P := by
  rw [four_apply, h.2, h.2, h.2]
  module

/-- Even the weight-six derivative of a curvature is killed in
degree one. The dimension-five result alone does not cover it. -/
theorem four_singleton (x : Letter) (a : Fin 3) :
    four (word [(x, a)]) = 0 := by
  have action (c : Fin 3) : turn (halfTurn c) (FreeAlgebra.ι ℂ (x, a)) =
      (if a = c then (1 : ℂ) else -1) • FreeAlgebra.ι ℂ (x, a) := by
    simp only [turn, FreeAlgebra.lift_ι_apply, adj_halfTurn]
    rw [Finset.sum_eq_single a]
    · split_ifs <;> simp_all
    · intro b _ hb
      rw [if_neg hb.symm]
      simp
    · simp
  rw [four_apply, show word [(x, a)] = FreeAlgebra.ι ℂ (x, a) by simp [word]]
  simp only [action]
  fin_cases a <;> simp

theorem minimal (x : Letter) (h : x.weight ≤ 3) : ∃ α, x = .gluino [] α := by
  cases x with
  | curv ds μ ν => simp only [Letter.weight] at h; omega
  | gluino ds α =>
    simp only [Letter.weight] at h
    have he : ds.length = 0 := by omega
    exact ⟨α, by rw [List.length_eq_zero_iff.1 he]⟩

variable {B : Type*} [Ring B] [Algebra ℂ B]

theorem agree_two (F G : Raw →ₐ[ℂ] B)
    (h : ∀ α a, F (FreeAlgebra.ι ℂ (Letter.gluino [] α, a)) =
      G (FreeAlgebra.ι ℂ (Letter.gluino [] α, a)))
    (α β : Fin 4) (a b : Fin 3) :
    F (four (word [(.gluino [] α, a), (.gluino [] β, b)])) =
      G (four (word [(.gluino [] α, a), (.gluino [] β, b)])) := by
  simp only [four_apply, word, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, map_add, map_mul, turn, FreeAlgebra.lift_ι_apply, map_sum, map_smul, h]

theorem agree_four (F G : Raw →ₐ[ℂ] B)
    (h : ∀ α a, F (FreeAlgebra.ι ℂ (Letter.gluino [] α, a)) =
      G (FreeAlgebra.ι ℂ (Letter.gluino [] α, a)))
    {P : Raw} (hp : P ∈ rawDim 6) : F (four P) = G (four P) := by
  unfold rawDim at hp
  induction hp using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hi hj => simp only [map_add, hi, hj]
  | smul _ _ _ hi => simp only [map_smul, hi]
  | mem x hx =>
    obtain ⟨w, hw, hn, rfl⟩ := hx
    match w, hw, hn with
    | [(x, a)], _, _ => rw [four_singleton, map_zero, map_zero]
    | (x, a) :: (y, b) :: l, _, hn =>
      have hx := x.three_le
      have hy := y.three_le
      simp only [wordWeight, List.map_cons, List.sum_cons] at hn
      have he : l = [] := List.length_eq_zero_iff.1
        ((length_le_weight l).trans (by unfold wordWeight; omega) |>.antisymm (Nat.zero_le _))
      obtain ⟨α, rfl⟩ := minimal x (by omega)
      obtain ⟨β, rfl⟩ := minimal y (by omega)
      rw [he]
      exact agree_two F G h α β a b

theorem agree (F G : Raw →ₐ[ℂ] B)
    (h : ∀ α a, F (FreeAlgebra.ι ℂ (Letter.gluino [] α, a)) =
      G (FreeAlgebra.ι ℂ (Letter.gluino [] α, a)))
    {P : Raw} (hp : P ∈ polyDim 6) : F P = G P := by
  have e := agree_four F G h hp.1
  rw [four_invariant hp, map_smul, map_smul] at e
  exact (smul_right_injective B (by norm_num : (4 : ℂ) ≠ 0)) e

#print axioms MassLift.four
#print axioms MassLift.four_apply
#print axioms MassLift.four_invariant
#print axioms MassLift.four_singleton
#print axioms MassLift.minimal
#print axioms MassLift.agree_two
#print axioms MassLift.agree_four
#print axioms MassLift.agree

end MassLift
end
