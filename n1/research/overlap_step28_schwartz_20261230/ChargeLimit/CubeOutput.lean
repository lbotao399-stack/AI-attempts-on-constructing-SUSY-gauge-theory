import ChargeLimit.CubeUnpack

/-! The rotation matrix on vector-spinors of one chirality. The
sum over two spin rows loses no terms on projected inputs. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}

def R (i j u v : Fin 4) : ℂ :=
  if u = Equiv.swap i j v then sign i v else 0

def Y (c : Bool) (i j : Fin 4) : Matrix Output Output ℂ := Matrix.of fun p q =>
  R i j p.1 q.1 * turn i j (idx c p.2) (idx c q.2)

lemma short_sum {D : Mat} (h : proj c * D = D) (M : Mat) (i j : Fin 4) :
    ∑ a, M i (idx c a) * D (idx c a) j = (M * D) i j := by
  rw [Matrix.mul_apply,Fin.sum_univ_two,Fin.sum_univ_four]
  cases c
  · rw [support h (show side 2 ≠ false by decide),
      support h (show side 3 ≠ false by decide),mul_zero,mul_zero,add_zero,add_zero]
    rfl
  rw [support h (show side 0 ≠ true by decide),
    support h (show side 1 ≠ true by decide),mul_zero,mul_zero,zero_add,zero_add]
  rfl

lemma Rows.Y_mul (h : Rows c A) (i j μ : Fin 4) (a : Fin 2) (q : Pair) (b : Fin 4) :
    (Y c i j * pack c A) (Equiv.swap i j μ,a) (q,b) =
      sign i μ * (turn i j * A μ q.val.1 q.val.2) (idx c a) b := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Y,of_apply,R,(Equiv.swap i j).injective.eq_iff,pack_apply,ite_mul,zero_mul,
    ← Finset.ite_sum_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true,mul_assoc,
    ← Finset.mul_sum,short_sum (h.chiral _ _ _)]

end ChargeLimit.Cube
