import TargetThinAnnihilator.Peel

/-! All slots reduced independently. Each input loses the coordinates marked at other positions. The common Gaussian is changed only once. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
variable {α : Type*} (S : α → List n) (F : α → Grass n)
theorem together (w : List α) (M : Matrix n n ℂ) (L R : Grass n) :
    berezinOn (gaussianOn M * (L * (processed S F M w * R))) =
      berezinOn (gaussianOn (mask S w M) *
        (excise (region S w) L * (clipped S F w * excise (region S w) R))) := by
  induction w generalizing F M L R with
  | nil => rfl
  | cons i w ih =>
    rw [processed_cons, mul_assoc (piece _ _ _), peel, excise_mul (S i) (processed _ _ _ _),
      excise_processed, ih, excise_clipped, excise_mul (region S w), excise_gauss,
      excise_mul (region S w), region_cons, excise_append, excise_append,
      excise_swap (region S w) (S i) L, excise_swap (region S w) (S i) R, clipped,
      mask, add_comm, gauss_sum]
    simp only [mul_assoc]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.together
