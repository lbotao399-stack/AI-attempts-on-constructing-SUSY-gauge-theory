import ChargeLimit.ChannelMeasure

/-! The untrimmed product rule for the third slot, as in the actual divergence stencils. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Channel
open Cube
variable {i j r s μ α β : Fin 4} {c : Bool} {A B : Kernel}

def curvaturePart (c : Bool) (r : Read) := combine c (r 2) (r 3) + r 4 • force c

lemma curvature_current (c : Bool) (r : Read) : Current c (curvaturePart c r) :=
  (space c).add_mem (combine_current _ _ _) (scalar_current _ _)

theorem trim_curvature (c : Bool) (r : Read) :
    trim (curvaturePart c r) = productRule r • force c := by
  rw [curvaturePart,trim_add,trim_combine,trim_scale,(force_closed c).trim,
    productRule,add_smul]

def stencil (t : ℂ) (c : Bool) (r : Read) :=
  measured t (combine c (r 0) (r 1)) (combine c (r 2) (r 3)) (curvaturePart c r)

variable {t : ℂ} {P Q R : Kernel}

theorem stencil_iff (ht : t ≠ 0) (hp : Current c P) (hq : Current c Q) (hr : Weak c R)
    (r : Read) : measured t P Q R = stencil t c r ↔ matchesJet c P Q R r := by
  rw [stencil,detect ht hp.skew hq.skew (combine_current _ _ _).skew
    (combine_current _ _ _).skew,matchesJet,
    quotient hr.skew (curvature_current _ _).skew,trim_curvature,
    quotient hr.skew (scalar_current _ _).skew,(scalar_closed _ _).trim]
  exact and_congr eq_comm (and_congr eq_comm Iff.rfl)

theorem unique_stencil (ht : t ≠ 0) (hp : Current c P) (hq : Current c Q) (hr : Weak c R) :
    ∃! r : Read, measured t P Q R = stencil t c r := by
  simp_rw [stencil_iff ht hp hq hr]
  exact unique_readings hp hq hr

end ChargeLimit.Channel
