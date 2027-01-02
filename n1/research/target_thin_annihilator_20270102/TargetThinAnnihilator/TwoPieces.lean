import TargetThinAnnihilator.Blocks

/-! Independent reductions at two insertions delete every Gaussian edge incident to both blocks. The exterior order and the last spectator remain fixed. -/

namespace TargetThinAnnihilator
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

open TargetThinGluino
theorem first_piece (B : Matrix n n ℂ) (s : List n) (Y W : Grass n) :
    berezinOn (gaussianOn B * (piece B s Y * W)) =
      berezinOn (gaussianOn B * (Y * excise s W)) := by
  rw [← mul_assoc, unpiece, transpose_full, mul_assoc]

theorem pair_formula (M : Matrix n n ℂ) (s t : List n) (A B W : Grass n)
    (hA : freeOf t A) (hB : freeOf s B) (hW : freeOf s W) (hT : freeOf t W) :
    berezinOn (gaussianOn M * (piece M s A * (piece M t B * W))) =
      berezinOn (gaussianOn (sever s t M) * (A * (B * W))) := by
  rw [first_piece, excise_mul, excise_free hW, piece, excise_mul, excise_full,
    excise_mul, excise_free hB]
  rw [← mul_assoc, mul_assoc (excise s (gaussianOn (-M))), ← mul_assoc,
    full_middle, excise_free hT, excise_mul, excise_mul, excise_free hA]
  simp only [excise_gauss, sever, gauss_sum]
  rw [mul_assoc (gaussianOn (strip t M)) A, gauss_swap A]
  simp only [mul_assoc]
  rw [← mul_assoc A (gaussianOn (strip s M)), gauss_swap A, mul_assoc]

end
end TargetThinAnnihilator

#print axioms TargetThinAnnihilator.first_piece
#print axioms TargetThinAnnihilator.pair_formula
