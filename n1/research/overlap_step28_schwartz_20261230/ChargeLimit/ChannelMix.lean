import ChargeLimit.ChannelPatterns

/-! The 02 turn mixes the two spin coordinates in each Weyl block. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

variable {U : Triple} {k : Fin 4}

def orient02 : Fin 4 → ℂ := ![1,-1,1,-1]

lemma orient_ne (i : Fin 4) : orient02 i ≠ 0 := by fin_cases i <;> simp [orient02]

lemma mix (p i : Fin 4) : turn 0 2 p i =
    (if p = i then 1 else 0) + (if p = peer i then orient02 i else 0) := by
  fin_cases p <;> fin_cases i <;> simp [turn,gamma,
    Matrix.cons_val_two,Matrix.cons_val_three,peer,orient02]

lemma sum_mix (i : Fin 4) (f : Fin 4 → ℂ) :
    ∑ t, turn 0 2 t i * f t = f i + orient02 i * f (peer i) := by
  simp [mix,add_mul,ite_mul,Finset.sum_add_distrib]

lemma mix_eq (U : Triple) (α i j k : Fin 4) :
    rotateTriple (turn 0 2) U α i j k =
      (U α i j k + orient02 k * U α i j (peer k)) +
        orient02 j * (U α i (peer j) k + orient02 k * U α i (peer j) (peer k)) +
      orient02 i * ((U α (peer i) j k + orient02 k * U α (peer i) j (peer k)) +
        orient02 j * (U α (peer i) (peer j) k +
          orient02 k * U α (peer i) (peer j) (peer k))) := by
  simp only [rotateTriple,mul_assoc,← Finset.mul_sum,sum_mix]

lemma Cubic.zero_mix (h : Cubic U) (hn : peer i ≠ j) (α : Fin 4) :
    rotateTriple (turn 0 2) U α i j j = 0 := by
  rw [h.move 0 2 (by decide)]
  simp only [h.diagonal hn,mul_zero,Finset.sum_const_zero]

end ChargeLimit.Channel
