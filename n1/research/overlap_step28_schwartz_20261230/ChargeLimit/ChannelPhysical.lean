import ChargeLimit.ChannelParts

/-! Eliminating the fifth component leaves a single probe-independent pair and one explicit third-order profile residual. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

variable {N : ℕ+}

def columns (r : Read) (f : Lattice N → ℂ) (d J K : FieldTable N) (w : ℂ) :=
  r 0 * weighted d J + r 1 * weighted d K +
    r 2 * transfer f J + r 3 * transfer f K + r 4 * w

def errorTerm (r : Read) (f : Lattice N → ℂ) (d J K : FieldTable N) :=
  r 0 * residual f d J + r 1 * residual f d K

theorem physical (r : Read) (hr : r 4 = 0) (f : Lattice N → ℂ)
    (d J K : FieldTable N) (w : ℂ) :
    columns r f d J K w =
      primary r * transfer f J + secondary r * transfer f K + errorTerm r f d J K := by
  rw [columns,split_profile f d J,split_profile f d K,hr,errorTerm,primary,secondary]
  ring

lemma centered_exact (r : Read) (hr : r 4 = 0) (f : Lattice N → ℂ)
    (J K : FieldTable N) (w : ℂ) :
    columns r f (central f) J K w =
      primary r * transfer f J + secondary r * transfer f K := by
  rw [physical r hr]
  simp [errorTerm,residual,weighted]

end ChargeLimit.Channel
