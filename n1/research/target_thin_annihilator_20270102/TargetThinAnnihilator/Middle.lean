import TargetThinAnnihilator.Fixed

/-! Transpose an arbitrary block of occupied coordinates through both neighbouring polynomials in their given order. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
theorem retain_middle (i : n) (L Y R : Grass n) :
    berezinOn (L * (retain i Y * R)) =
      berezinOn (Paper.subst (Paper.drop i) L * (Y * Paper.subst (Paper.drop i) R)) := by
  let d := Paper.subst (Paper.drop i)
  have h1 : L * retain i Y = d L * retain i Y := by
    have h := overlap_zero i L Y
    rw [retain_apply i L, sub_mul, sub_eq_zero] at h
    exact h
  have h2 : retain i Y * R = retain i Y * d R := by
    have h := overlap_zero i Y R
    rw [retain_apply i R, mul_sub, sub_eq_zero] at h
    exact h
  rw [← mul_assoc, h1, mul_assoc, h2, retain_apply, sub_mul, mul_sub, map_sub]
  have h : berezinOn (d L * (d Y * d R)) = 0 := by
    rw [← map_mul, ← map_mul]
    exact berezin_drop i _
  rw [h, sub_zero]

theorem drop_retain (i j : n) (Y : Grass n) :
    Paper.subst (Paper.drop i) (retain j Y) = retain j (Paper.subst (Paper.drop i) Y) := by
  rw [retain_apply, map_sub, drop_exchange, retain_apply]

theorem drop_excise (i : n) (s : List n) (Y : Grass n) :
    Paper.subst (Paper.drop i) (excise s Y) = excise s (Paper.subst (Paper.drop i) Y) := by
  induction s with
  | nil => rfl
  | cons j s ih => rw [excise_cons, drop_exchange, ih, excise_cons]

theorem full_middle (s : List n) (L Y R : Grass n) :
    berezinOn (L * (full s Y * R)) =
      berezinOn (excise s L * (Y * excise s R)) := by
  induction s generalizing Y with
  | nil => rfl
  | cons i s ih =>
    change berezinOn (L * (full s (retain i Y) * R)) = _
    rw [ih, retain_middle, excise_cons, excise_cons]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.retain_middle
#print axioms TargetThinAnnihilator.drop_retain
#print axioms TargetThinAnnihilator.drop_excise
#print axioms TargetThinAnnihilator.full_middle
