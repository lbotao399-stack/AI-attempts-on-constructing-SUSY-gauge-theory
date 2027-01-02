import TargetThinGluino.AbsentOps

/-! The physical space has even dimension. Its Gaussian reading is invariant under the original seam automorphism. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetReconstruction
theorem parity_gen (p : Component N) : gluinoParity (gen p) = -gen p := by
  simp only [gen, gluinoParity, ExteriorAlgebra.map_apply_ι, LinearMap.neg_apply,
    LinearMap.id_apply, map_neg]

theorem parity_neg (Y : Grassmann N) :
    gluinoParity Y = subst (-1 : Matrix (Component N) (Component N) ℂ) Y := by
  induction Y using grass_induction with
  | one => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | smul a x hx => rw [map_smul, map_smul, hx]
  | mul x j hx =>
    rw [map_mul, map_mul, hx, parity_gen, subst_gen]
    simp [Matrix.one_apply]

theorem parity_twice (Y : Grassmann N) : gluinoParity (gluinoParity Y) = Y := by
  induction Y using grass_induction with
  | one => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul a x hx => simp only [map_smul, hx]
  | mul x j hx => simp only [map_mul, hx, parity_gen, map_neg, neg_neg]

theorem parity_gaussian (M : Matrix (Component N) (Component N) ℂ) (Y : Grassmann N) :
    berezinOn (gaussianOn M * gluinoParity Y) = berezinOn (gaussianOn M * Y) := by
  rw [parity_neg]
  apply berezin_change
  · simp
  · rw [det_neg, det_one, mul_one]
    apply Even.neg_one_pow
    simp only [Component, Fintype.card_prod, Fintype.card_fin]
    exact Even.mul_left (Even.mul_right (by decide : Even 4) _) _

end
end TargetThinGluino

#print axioms TargetThinGluino.parity_gen
#print axioms TargetThinGluino.parity_neg
#print axioms TargetThinGluino.parity_twice
#print axioms TargetThinGluino.parity_gaussian
