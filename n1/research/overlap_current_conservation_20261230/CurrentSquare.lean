import ChargeExpansion

/-!
# Nilpotence of the undotted variation and the upper chiral component
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace CurrentBalance
variable {T : Theory}

theorem square_zero (s : Seed T) (d : Data T) (α) (V : T.L) :
    T.δ α (T.δ α V) = 0 := by
  have j := anti s d α α V
  rw [← two_smul ℂ] at j
  exact (smul_eq_zero.mp j).resolve_left (by norm_num)

theorem kill_top (s : Seed T) (d : Data T) (α) : T.δ α T.F = 0 := by
  unfold F lam
  rw [map_smul]
  fin_cases α
  · exact (congrArg (fun y : T.L => (2 : ℂ) • y) (square_zero s d 0 (T.δ 1 T.φ))).trans (smul_zero _)
  · have r := anti s d 1 0 (T.δ 1 T.φ)
    rw [square_zero s d, map_zero, add_zero] at r
    exact (congrArg (fun y : T.L => (2 : ℂ) • y) r).trans (smul_zero _)

#print axioms CurrentBalance.square_zero
#print axioms CurrentBalance.kill_top
end CurrentBalance
