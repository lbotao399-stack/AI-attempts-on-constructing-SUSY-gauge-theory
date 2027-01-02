import TraceSpin
import YM.CF.Mir.Border

/-! # Covariance of the Wilson kernel under a change of cut

The site signs of the library move all four antiperiodic cuts at once.
The colour representation is the adjoint representation used in Paper.
-/
namespace Paper.Reflection
open YM.CF.Mir
noncomputable section
variable {N : ℕ+} (c d : Lattice N)

def cutPull : FieldOp N →ₐ[ℝ] FieldOp N :=
  signedPull (Equiv.refl _) (fun p => edging c d p.1) (fun _ => edging_n c d _)

theorem cutPull_apply (A : FieldOp N) (p q : Component N) :
    cutPull c d A p q = edging c d p.1 * edging c d q.1 * A p q := rfl

theorem cutPull_star (A : FieldOp N) :
    cutPull c d (star A) = star (cutPull c d A) :=
  signedPull_star (Equiv.refl _) (fun p => edging c d p.1) (fun _ => edging_n c d _)
    (fun _ => edging_r c d _) A

theorem cutPull_spin (A : Matrix (Fin 4) (Fin 4) ℂ) :
    cutPull c d (onSpin A) = onSpin A := by
  ext ⟨x,s,a⟩ ⟨y,t,b⟩
  by_cases h : x = y
  · subst y; simp [cutPull_apply,edging_n]
  simp [cutPull_apply,onSpin,h]

variable (U : GaugeField N)

theorem cutPull_hopping (i : Fin 4) :
    cutPull c d (hopping c U i) = hopping d U i := by
  ext ⟨x,s,a⟩ ⟨y,t,b⟩
  simp only [cutPull_apply,hopping,Matrix.of_apply]
  by_cases he : x + unitStep i = y
  · subst y
    simp only [if_true]
    have h : edging c d x * (if x i = c i then (-1:ℂ) else 1) =
        (if x i = d i then (-1:ℂ) else 1) * edging c d (x + unitStep i) :=
      edge_jump c d x i
    rw [← mul_assoc, mul_right_comm (edging c d x), h, mul_assoc
      (if x i = d i then (-1:ℂ) else 1), edging_n, mul_one]
  simp [he]

theorem cutPull_hermitianWilson :
    cutPull c d (hermitianWilson c U) = hermitianWilson d U := by
  simp only [hermitianWilson,wilson,map_add,map_neg,map_one,map_sum,map_sub,map_smul,
    map_mul,cutPull_spin,cutPull_star,cutPull_hopping]

theorem cut_wilson (p q : Component N) :
    hermitianWilson d U p q =
      edging c d p.1 * edging c d q.1 * hermitianWilson c U p q := by
  rw [← cutPull_hermitianWilson c d U,cutPull_apply]

end
end Paper.Reflection
