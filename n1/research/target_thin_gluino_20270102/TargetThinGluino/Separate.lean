import TargetThinGluino.LocalContact

/-! The contact after averaging the corrected insertion alone. The original spectator stands to its right in the physical reading. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

theorem separate (a : Cᵀ = -C) (s : C * C = -1)
    (b : (C * D)ᵀ = -(C * D)) (i : n) (P : Rows n) (W : Grass n) :
    berezinOn (gaussianOn (C * D) * (foldAux C (corrected C D i P) * W)) =
      Complex.I * berezinOn
        (gaussianOn (C * D) * (foldAux C (product P) * cutRow C i W)) := by
  rw [with_raw, with_raw, right_contact a s b, mul_left_comm]

theorem separate_zero (a : Cᵀ = -C) (s : C * C = -1)
    (b : (C * D)ᵀ = -(C * D)) (i : n) (P : Rows n) (W : Grass n)
    (z : cutRow C i W = 0) :
    berezinOn (gaussianOn (C * D) * (foldAux C (corrected C D i P) * W)) = 0 := by
  rw [separate a s b, z, mul_zero, mul_zero, map_zero, mul_zero]

end
end TargetThinGluino

#print axioms TargetThinGluino.separate
#print axioms TargetThinGluino.separate_zero
