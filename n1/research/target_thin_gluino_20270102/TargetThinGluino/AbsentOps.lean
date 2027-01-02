import TargetThinGluino.Absent
import TargetReconstruction.Statements.TargetCutoffs

/-! Stability of a missing site and colour under multiplication and the seam automorphism. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

variable {i : Component N} {A B : Grassmann N}

theorem absent_zero (i : Component N) : absent i 0 := fun _ _ _ => map_zero _

theorem absent_one (i : Component N) : absent i 1 := fun _ _ _ => map_one _

theorem absent.smul (a : ℂ) (h : absent i A) : absent i (a • A) := by
  intro j e g
  rw [map_smul, h j e g]

theorem absent.mul (ha : absent i A) (hb : absent i B) : absent i (A * B) := by
  intro j e g
  rw [map_mul, ha j e g, hb j e g]

theorem absent.add (ha : absent i A) (hb : absent i B) : absent i (A + B) := by
  intro j e g
  rw [map_add, ha j e g, hb j e g]

theorem absent_sum {α : Type*} (s : Finset α) {f : α → Grassmann N}
    (h : ∀ x ∈ s, absent i (f x)) : absent i (∑ x ∈ s, f x) := by
  intro j e g
  rw [map_sum]
  exact Finset.sum_congr rfl (fun x hx => h x hx j e g)

open TargetReconstruction

theorem drop_parity (j : Component N) (W : Grassmann N) :
    subst (Paper.drop j) (gluinoParity W) = gluinoParity (subst (Paper.drop j) W) := by
  have l (u : Component N) : gluinoParity (gen u) = -gen u := by
    simp only [gen, gluinoParity, ExteriorAlgebra.map_apply_ι, LinearMap.neg_apply,
      LinearMap.id_apply, map_neg]
  induction W using grass_induction with
  | one => simp only [map_one]
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul a x hx => simp only [map_smul, hx]
  | mul x r hx =>
    simp only [map_mul, hx, l, map_neg, drop_gen]
    split_ifs <;> simp only [map_zero, neg_zero, l]

theorem absent.parity (h : absent i A) : absent i (gluinoParity A) := by
  intro j e g
  rw [drop_parity, h j e g]

end
end TargetThinGluino

#print axioms TargetThinGluino.absent_zero
#print axioms TargetThinGluino.absent_one
#print axioms TargetThinGluino.absent.smul
#print axioms TargetThinGluino.absent.mul
#print axioms TargetThinGluino.absent.add
#print axioms TargetThinGluino.absent_sum
#print axioms TargetThinGluino.drop_parity
#print axioms TargetThinGluino.absent.parity
