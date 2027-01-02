import TargetThinAnnihilator.Untwist

/-! Single generator projection and its transpose for the unweighted Berezin pairing. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
def retain (i : n) : Grass n →ₗ[ℂ] Grass n :=
  LinearMap.id - (Paper.subst (Paper.drop i)).toLinearMap

theorem retain_apply (i : n) (Y : Grass n) :
    retain i Y = Y - Paper.subst (Paper.drop i) Y := rfl

theorem retained (i : n) (Y : Grass n) :
    retain i Y = Paper.deriv i Y * gen i := by
  rw [retain_apply, drop_spec, sub_sub_cancel]

theorem overlap_zero (i : n) (Y W : Grass n) :
    retain i Y * retain i W = 0 := by
  rw [retained, retained, swap_involute (Paper.deriv i W) i, ← mul_assoc,
    mul_assoc (Paper.deriv i Y), gen_sq, mul_zero, zero_mul]

theorem berezin_drop (i : n) (Y : Grass n) :
    berezinOn (Paper.subst (Paper.drop i) Y) = 0 := by
  have d : det (Paper.drop i) = 0 := by
    unfold Paper.drop
    rw [det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [berezin_subst, d, zero_mul]

theorem transpose_retain (i : n) (Y W : Grass n) :
    berezinOn (retain i Y * W) = berezinOn (Y * Paper.subst (Paper.drop i) W) := by
  have h := overlap_zero i Y W
  rw [retain_apply i W, mul_sub, sub_eq_zero] at h
  rw [h, retain_apply, sub_mul, ← map_mul, map_sub, berezin_drop, sub_zero]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.retain
#print axioms TargetThinAnnihilator.retain_apply
#print axioms TargetThinAnnihilator.retained
#print axioms TargetThinAnnihilator.overlap_zero
#print axioms TargetThinAnnihilator.berezin_drop
#print axioms TargetThinAnnihilator.transpose_retain
