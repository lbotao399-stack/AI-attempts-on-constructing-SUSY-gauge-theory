import ChargeLimit.CubeCenter

/-! Restricting a central matrix to either output chirality leaves
a single scalar, which can be read at the fixed pivot of that block. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {B : Mat}

def read (c : Bool) (B : Mat) : ℂ := B (pivot c) (pivot c)

lemma read_proj (z : ℂ) (c : Bool) : read c (z • proj c) = z := by
  simp [read,pivot_one]

lemma Central.entry (h : Central B) (hp : proj c * B = B) (i : Fin 4) :
    B i i = read c B * mask c i := by
  have hi := congrArg (fun M : Mat => M i i) hp
  rw [proj,diagonal_mul] at hi
  cases c <;> fin_cases i <;>
    simp [read,mask,side,pivot,h.blocks.1,h.blocks.2] at hi ⊢ <;> exact hi.symm

theorem Central.scalar (h : Central B) (hp : proj c * B = B) :
    B = read c B • proj c := by
  conv_lhs => rw [h.diagonal]
  ext i j
  rw [diagonal_apply,Matrix.smul_apply,proj,diagonal_apply,smul_eq_mul]
  split
  · exact h.entry hp _
  exact (mul_zero _).symm

end ChargeLimit.Cube
