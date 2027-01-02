import TargetThinGluino.Equation

/-! Move precisely the internal deletions to the left. The untouched factor stays on its original side of each deleted product. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix
open scoped Matrix.Norms.L2Operator
variable {n : Type*} [Fintype n] [DecidableEq n]
    {C D B : Matrix n n ℂ}

def hit (K : Matrix n n ℂ) (i : n) (w : Rows n) : Grass (n ⊕ n) :=
  row K (fun r => erase r w) i

def corrected (C D : Matrix n n ℂ) (i : n) (P : Rows n) : Grass (n ⊕ n) :=
  row D X i * product P - hit (contact C D) i P

theorem hit_append (K : Matrix n n ℂ) (i : n) (P W : Rows n) :
    hit K i (P ++ W) =
      hit K i P * product W + parity P • (product P * hit K i W) := by
  simp only [hit, row, erase_append, smul_add, Finset.sum_add_distrib, Finset.sum_mul,
    Finset.mul_sum, smul_mul_assoc, Finset.smul_sum, mul_smul_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem stencil (a : Cᵀ = -C) (s : C * C = -1)
    (b : (C * D)ᵀ = -(C * D)) (i : n) (P W : Rows n) :
    read C (C * D) (corrected C D i P * product W) =
      read C (C * D) (parity P • (product P * hit (contact C D) i W)) := by
  have z : read C (C * D) (row D X i * product (P ++ W)) =
      read C (C * D) (hit (contact C D) i (P ++ W)) := field_equation a s b i _
  rw [product_append, hit_append, map_add] at z
  rw [corrected, sub_mul, mul_assoc, map_sub, z, add_sub_cancel_left]

theorem empty (a : Cᵀ = -C) (s : C * C = -1)
    (b : (C * D)ᵀ = -(C * D)) (i : n) (P : Rows n) :
    read C (C * D) (corrected C D i P) = 0 := by
  rw [corrected, map_sub, field_equation a s b, hit, sub_self]

end
end TargetThinGluino

#print axioms TargetThinGluino.hit
#print axioms TargetThinGluino.corrected
#print axioms TargetThinGluino.hit_append
#print axioms TargetThinGluino.stencil
#print axioms TargetThinGluino.empty
