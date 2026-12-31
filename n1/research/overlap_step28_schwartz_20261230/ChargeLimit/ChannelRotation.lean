import ChargeLimit.ChannelQuotient

/-! Rotation of the input and output of a derivative-curvature row. Both actions commute with removal of the cyclic part. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

def onOutput (U : Mat) (A : Kernel) : Kernel := fun μ r s => U * A μ r s

def onInput (i j : Fin 4) (A : Kernel) : Kernel := fun μ r s =>
  orient i μ r s • (A (Equiv.swap i j μ) (Equiv.swap i j r) (Equiv.swap i j s) * turn i j)

lemma skew_output (h : Skew A) (U : Mat) : Skew (onOutput U A) := by
  intro μ r s
  rw [onOutput,onOutput,h μ r s,Matrix.mul_neg]

lemma skew_input (h : Skew A) (i j : Fin 4) : Skew (onInput i j A) := by
  intro μ r s
  rw [onInput,onInput,orient,orient,mul_comm (sign i s) (sign i r),
    h _ (Equiv.swap i j r),Matrix.neg_mul,smul_neg]

lemma trim_output (U : Mat) (A : Kernel) :
    trim (onOutput U A) = onOutput U (trim A) := by
  funext μ r s
  simp only [trim_eq,onOutput,alt,Matrix.mul_sub,Matrix.mul_add,Matrix.mul_smul]

lemma orient_cycle (i μ r s : Fin 4) : orient i r s μ = orient i μ r s := by
  unfold orient
  ac_rfl

lemma trim_input (i j : Fin 4) (A : Kernel) :
    trim (onInput i j A) = onInput i j (trim A) := by
  funext μ r s
  simp only [trim_eq,onInput,alt,orient_cycle i r s μ,orient_cycle i μ r s,
    Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul]
  module

end ChargeLimit.Channel
