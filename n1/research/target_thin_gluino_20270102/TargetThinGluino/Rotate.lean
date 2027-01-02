import TargetThinGluino.Parity

/-! Moving a prefix to the far end of a Berezin reading acts by the seam automorphism on that prefix. No homogeneity is required. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetReconstruction
variable (M : Matrix (Component N) (Component N) ℂ)

theorem rotate_gen (j : Component N) (Y : Grassmann N) :
    berezinOn (gaussianOn M * (gen j * Y)) = -berezinOn (gaussianOn M * (Y * gen j)) := by
  rw [swap_involute Y j, ← parity_neg, ← parity_gaussian M (gen j * Y),
    map_mul gluinoParity, parity_gen, neg_mul, mul_neg, map_neg]

theorem rotate (A Y : Grassmann N) :
    berezinOn (gaussianOn M * (A * Y)) =
    berezinOn (gaussianOn M * (Y * gluinoParity A)) := by
  induction A using grass_induction generalizing Y with
  | one => simp
  | add x y hx hy =>
    simp only [add_mul, mul_add, map_add, hx, hy]
  | smul a x hx =>
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, hx]
  | mul x j hx =>
    rw [mul_assoc x, hx, mul_assoc (gen j), rotate_gen, map_mul gluinoParity, parity_gen,
        mul_neg, mul_neg, mul_neg, map_neg, mul_assoc Y]

theorem middle_zero (hc : IsCutoff c) (U : Links N) (hw : wilsonWeight β c U ≠ 0)
    {i : Component N} (P : Rows (Component N)) {L R : Grassmann N}
    (hl : absent i L) (hr : absent i R) :
    berezinOn (gaussianOn (charge N * dirac U) *
      (L * (foldAux (charge N) (corrected (charge N) (dirac U) i P) * R))) = 0 := by
  rw [rotate, mul_assoc _ R, separate charge_transpose field_square (support_skew hc U hw),
    absent_cut (hr.mul hl.parity)]
  simp

end
end TargetThinGluino

#print axioms TargetThinGluino.rotate_gen
#print axioms TargetThinGluino.rotate
#print axioms TargetThinGluino.middle_zero
