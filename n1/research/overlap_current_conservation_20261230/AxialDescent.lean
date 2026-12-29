import BalanceMixed
import AxialTrace
import CurrentSquare

/-!
# Mixed variation of the antichiral highest component
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

theorem dd_bar (s : Seed T) (a b c) (V : T.L) :
    T.δb a (T.dd b c V) = T.dd b c (T.δb a V) := by
  simp only [dd, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
    (commuting_charge s _ _ _).2]

theorem upper_bar (s : Seed T) (d : Data T) (a : Fin 2) :
    T.δ a T.Fb = (-2 * (T.a : ℂ)) •
      (T.dd a 0 (T.lamb 1) - T.dd a 1 (T.lamb 0)) := by
  have v := mixed s d a 0 (T.lamb 1)
  rw [mixed_low s d, map_smul, dd_bar s] at v
  unfold Fb
  rw [map_smul, eq_sub_of_add_eq v, ← smul_sub, smul_smul]
  rfl

theorem axial_descent (s : Seed T) (d : Data T) (a : Fin 2) :
    T.δ a T.divR = (-(2 * T.r / 3)) •
      (T.dd a 0 (T.lamb 1) - T.dd a 1 (T.lamb 0)) := by
  have k := congrArg (T.δ a) (axial_trace s d)
  rw [map_smul, map_sub, map_smul, map_smul, kill_top s d, smul_zero, sub_zero, upper_bar s d a] at k
  have nz : 3 * (T.a : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr s.a_pos.ne')
  apply (smul_right_injective _ nz)
  dsimp only
  rw [k, smul_smul, smul_smul]
  congr 1
  ring

#print axioms CurrentBalance.dd_bar
#print axioms CurrentBalance.upper_bar
#print axioms CurrentBalance.axial_descent
end CurrentBalance
