import ChargeLimit.ScalarSeries
import ChargeLimit.ScalarReal

/-! The real part gives the full oriented generating polynomial.
The imaginary part vanishes coefficient by coefficient. -/
noncomputable section
open Paper Polynomial
namespace ChargeLimit.ScalarMass
variable {p g h : ℝ[X]} {x y z : ℝ} {q j : ℕ}

variable {N : ℕ+} {A : FieldOp N} {cut : Lattice N} {V : GaugeField N}

def source (cut : Lattice N) (V : GaugeField N) : ℝ[X] :=
  component (matrix cut V) Complex.reLm

theorem source_eval (cut : Lattice N) (h : Regular V) (hx : 0 < x) :
    (source cut V).eval x = lifted cut V x := by
  rw [source,series,physical cut h hx]
  rfl

theorem source_coeff (cut : Lattice N) (h : Regular V) (j : ℕ) :
    ((source cut V).coeff j : ℂ) = Minor.value (matrix cut V) (moment N j) := by
  have he : component (matrix cut V) Complex.imLm = 0 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((Set.Ioi_infinite (0:ℝ)).mono ?_)
    intro x hx
    change eval x _ = eval x _
    rw [series,physical cut h (show 0 < x from hx),eval_zero]
    rfl
  have hi := congrArg (fun p : ℝ[X] => p.coeff j) he
  rw [coordinate,coeff_zero] at hi
  rw [source,coordinate]
  exact Complex.ext rfl hi.symm

end ChargeLimit.ScalarMass
