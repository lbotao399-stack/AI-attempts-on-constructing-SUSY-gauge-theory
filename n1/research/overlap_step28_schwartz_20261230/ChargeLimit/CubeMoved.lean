import ChargeLimit.CubeInput
import ChargeLimit.CubeOutput

/-! Both sides of an intertwining equation are projected alternating
rows. Testing their independent entries is an exact equivalence. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}

def lhs (i j : Fin 4) (A : Kernel) : Kernel :=
  fun μ r s => turn i j * A μ r s

def rhs (i j : Fin 4) (A : Kernel) : Kernel :=
  fun μ r s => orient i μ r s •
    (A (Equiv.swap i j μ) (Equiv.swap i j r) (Equiv.swap i j s) * turn i j)

lemma Rows.lhs_rows (h : Rows c A) (i j : Fin 4) : Rows c (lhs i j A) := by
  constructor
  · intro μ r
    simp [lhs,h.zero]
  · intro μ r s
    rw [lhs,lhs,h.skew μ r s,mul_neg]
  intro μ r s
  rw [lhs,← Matrix.mul_assoc,← turn_proj,Matrix.mul_assoc,h.chiral]

lemma Rows.rhs_rows (h : Rows c A) (i j : Fin 4) : Rows c (rhs i j A) := by
  constructor
  · intro μ r
    simp [rhs,h.zero]
  · intro μ r s
    rw [rhs,rhs,h.skew _ (Equiv.swap i j r) (Equiv.swap i j s),neg_mul,smul_neg,
      orient,orient,mul_comm (sign i s)]
  intro μ r s
  rw [rhs,Matrix.mul_smul,← Matrix.mul_assoc,h.chiral]

lemma signed_eq (i μ r s : Fin 4) (a b : ℂ) :
    sign i μ * a = twoSign i r s * b ↔ a = orient i μ r s * b := by
  have e : sign i μ * orient i μ r s = twoSign i r s := by
    rw [orient,mul_comm,mul_assoc,sign_sq,mul_one]
    rfl
  rw [← e,mul_assoc]
  exact mul_right_inj' (left_ne_zero_of_mul_eq_one (sign_sq i μ))

end ChargeLimit.Cube
