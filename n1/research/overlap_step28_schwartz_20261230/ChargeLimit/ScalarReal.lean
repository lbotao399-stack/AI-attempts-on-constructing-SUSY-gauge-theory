import ChargeLimit.ScalarScale

/-! At positive additive mass the orientation is fixed by the physical
interpolated Pfaffian, even when the massless Pfaffian vanishes. -/
noncomputable section
open Paper Polynomial
namespace ChargeLimit.ScalarMass
variable {p g h : ℝ[X]} {x y z : ℝ} {q j : ℕ}

variable {N : ℕ+} {A : FieldOp N} {cut : Lattice N} {V : GaugeField N}

open scoped ComplexOrder

theorem axis (cut : Lattice N) (h : Regular V) (hx : 0 < x) :
    (↑‖gluinoIntegral cut V (mass x) 0‖ : ℂ) = gluinoIntegral cut V (mass x) 0 := by
  have hp := gluino_pos cut V h (strict hx) (range hx.le).2
  have he := Complex.conj_eq_iff_re.mp (gluino_real cut V h (mass x))
  exact (congrArg Complex.ofReal ((congrArg norm he).symm.trans
    (Complex.norm_of_nonneg (Complex.le_def.mp hp.le).1))).trans he

def lifted (cut : Lattice N) (V : GaugeField N) (x : ℝ) :=
  (1+x)^pairsCount N * ‖gluinoIntegral cut V (mass x) 0‖

theorem lifted_pos (cut : Lattice N) (h : Regular V) (hx : 0 < x) :
    0 < lifted cut V x :=
  mul_pos (by positivity)
    (norm_pos_iff.mpr (gluino_pos cut V h (strict hx) (range hx.le).2).ne')

theorem physical (cut : Lattice N) (h : Regular V) (hx : 0 < x) :
    berezin (gaussian (matrix cut V + (x:ℂ) • Contact.C N)) / massIntegral N =
      (lifted cut V x : ℂ) := by
  rw [source_pf cut h hx.le,lifted,Complex.ofReal_mul,axis cut h hx]

end ChargeLimit.ScalarMass
