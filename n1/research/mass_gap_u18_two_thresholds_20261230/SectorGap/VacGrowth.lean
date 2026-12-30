import SectorGap.Alternating
import SectorGap.OneLetter

/-!
# Carrying the growth condition through a commuting letter

The letter need only have an adjoint on the invariant domain. At
order n the estimate uses the original vector at order 2n. It
avoids any bound on mixed moments and uses no bounded commutant.
-/

noncomputable section
namespace SectorGap.Defect
open Filter
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {D W Z : Module.End ℂ E} {x : E}

structure Denominator (D : Module.End ℂ E) : Prop where
  symm : ∀ y z, ⟪D y,z⟫_ℂ = ⟪y,D z⟫_ℂ
  pos : ∀ y, ‖y‖^2 ≤ (⟪y,D y⟫_ℂ).re

theorem doubled (a : Denominator D) (c : Commute D W)
    (adj : ∀ y v, ⟪y,W v⟫_ℂ = ⟪Z y,v⟫_ℂ) (x : E) (n : ℕ) :
    ‖(D^n) (W x)‖^2 ≤ ‖Z (W x)‖ * ‖(D^(2*n)) x‖ := by
  rw [← self_re,move_powers a.symm,← Module.End.mul_apply,← pow_add,← two_mul,
    ← Module.End.mul_apply,(c.pow_left _).eq,Module.End.mul_apply,adj]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

theorem Growth.carry (g : Growth D x) (a : Denominator D) (c : Commute D W)
    (adj : ∀ y v, ⟪y,W v⟫_ℂ = ⟪Z y,v⟫_ℂ) : Growth D (W x) := by
  obtain ⟨C,hC,b⟩ := g
  let R := max 1 ‖Z (W x)‖
  have hr : 1 ≤ R := le_max_left _ _
  have p := zero_lt_one.trans_le hr
  obtain ⟨m,e⟩ := eventually_atTop.mp b
  refine ⟨R*(2*C),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (m+1)] with n hn
  have cost : ‖Z (W x)‖ ≤ R^(2*n*2) :=
    (show ‖Z (W x)‖ ≤ R from le_max_right _ _).trans
      (by simpa using pow_le_pow_right₀ hr (show 1 ≤ 2*n*2 by omega))
  apply le_of_sq_le_sq _ (by positivity)
  refine (doubled a c adj x n).trans ((mul_le_mul cost (e (2*n) (by omega))
    (norm_nonneg _) (by positivity)).trans_eq ?_)
  push_cast
  rw [← pow_mul,show 2*(2*n) = 2*n*2 by omega,← mul_pow]
  congr 1
  ring

theorem pair_zero {A B : Module.End ℂ E} (a : Denominator A) (b : Denominator B)
    (ab : Commute A B) (f : E →L[ℂ] ℂ) (zero : ∀ z, f ((A*B) z) = 0)
    (ga : Growth A x) (gb : Growth B x) : f x = 0 := by
  apply cyclic b.symm b.pos gb
  intro n
  have g : Growth A ((B^(n+1)) x) :=
    ga.carry a (ab.pow_right _) (fun y v => (move_powers b.symm _ y v).symm)
  apply cyclic a.symm a.pos g
  intro m
  rw [← Module.End.mul_apply,pow_succ' A,pow_succ' B,← mul_assoc,
    mul_assoc A,(ab.pow_left m).eq,← mul_assoc,mul_assoc (A*B),Module.End.mul_apply]
  exact zero _

#print axioms SectorGap.Defect.doubled
#print axioms SectorGap.Defect.Growth.carry
#print axioms SectorGap.Defect.pair_zero
end SectorGap.Defect
