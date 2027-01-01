import ChargeLimit.APWaves

/-! A two-phase identity, also valid at zero or self-inverse momentum. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Screening

open Matrix
open Propagator (fourier frequency momentum)
variable {N : ℕ+} {cut k l p q : Lattice N} {i j : Fin 4}
open Dispersion (Spin Phase Momentum)
open scoped Kronecker

lemma swap_up (p q : Lattice N) (i : Fin 4) :
    q = p + unitStep i ↔ p = q - unitStep i := by rw [eq_sub_iff_add_eq,eq_comm]

lemma swap_down (p q : Lattice N) (i : Fin 4) :
    q = p - unitStep i ↔ p = q + unitStep i := (swap_up q p i).symm

lemma transfer (i : Fin 4) (p q : Lattice N) :
    amp false i p q * amp false i q p + amp true i p q * amp true i q p =
      (if q = p + unitStep i then (1:ℂ)/2 else 0) +
      (if q = p - unitStep i then (1:ℂ)/2 else 0) := by
  simp only [amp,swap_up p q i,swap_down p q i,weight,Bool.false_eq_true,if_false,if_true]
  split_ifs <;> apply Complex.ext <;> norm_num [Complex.star_def,div_eq_mul_inv]

lemma common (cut : Lattice N) (i : Fin 4) :
    second (shape cut i false) + second (shape cut i true) =
      dye (fun _ => (1/2:ℂ)) (L*L) := by
  rw [second,second,← dye_add]
  congr 1
  funext x
  simp only [shape,Bool.false_eq_true,if_false,if_true,← Complex.ofReal_add,← add_div,
    squares,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]

end ChargeLimit.Screening
