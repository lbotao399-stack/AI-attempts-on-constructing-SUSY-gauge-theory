import ChargeLimit.CubeKernel
import ChargeLimit.CubeScalar

/-! Squaring a quarter-turn fixes all three labels in the
normalized frame. Hence that frame is a scalar projector. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}

theorem Current.central (h : Current c A) (μ r s : Fin 4) :
    Central (reduced A μ r s) := by
  intro i j hij
  have he : turn i j * turn i j * reduced A μ r s =
      reduced A μ r s * (turn i j * turn i j) := by
    rw [Matrix.mul_assoc,h.reduce_move hij,← Matrix.mul_assoc,h.reduce_move hij]
    simp only [Equiv.swap_apply_self,Matrix.mul_assoc]
  rw [turn_sq hij.ne,Matrix.smul_mul,Matrix.mul_smul] at he
  exact (smul_right_injective _ (two_ne_zero' ℂ)) he

def value (c : Bool) (A : Kernel) (μ r s : Fin 4) := read c (reduced A μ r s)

lemma Current.scalar (h : Current c A) (μ r s : Fin 4) :
    reduced A μ r s = value c A μ r s • proj c :=
  (h.central μ r s).scalar (h.reduce_proj μ r s)

lemma Current.output (h : Current c A) (μ r s : Fin 4) :
    A μ r s = value c A μ r s • (proj c * tri μ r s) := by
  rw [← Matrix.smul_mul,← h.scalar,reduce_cancel]

lemma Current.value_swap (h : Current c A) (μ r s : Fin 4) :
    value c A μ s r = value c A μ r s := by
  rw [value,value,h.reduce_swap μ r s]

lemma Current.value_move (h : Current c A) (hij : i < j) (μ r s : Fin 4) :
    value c A (Equiv.swap i j μ) (Equiv.swap i j r) (Equiv.swap i j s) =
      value c A μ r s := by
  have ht := h.reduce_move hij μ r s
  have he := h.scalar μ r s
  rw [he,Matrix.mul_smul,turn_proj,← Matrix.smul_mul] at ht
  rw [value,← turn_cancel hij.ne ht,read_proj]

lemma Current.permute (h : Current c A) (i j μ r s : Fin 4) :
    value c A (Equiv.swap i j μ) (Equiv.swap i j r) (Equiv.swap i j s) =
      value c A μ r s := by
  rcases lt_trichotomy i j with hij|rfl|hij
  · exact h.value_move hij μ r s
  · simp
  rw [Equiv.swap_comm]
  exact h.value_move hij μ r s

end ChargeLimit.Cube
