import ChargeLimit.Brillouin.Diagonal

/-! The oriented free Pfaffian to the fourth power is the full product of squared singular values. Taking a log retains exactly the adjoint multiplicity three. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brillouin

open Matrix
open Propagator (flat fourier eigen momentum)
open FlatDet (reference)
open Bulk (count)
variable {N : ℕ+} {cut : Paper.Lattice N} {k : Paper.Lattice N} {m r t x y : ℝ}

lemma factor_pos (hm : m ∈ Icc (0:ℝ) 1) (hx : 0 < x) : 0 < MassBound.factor m x := by
  rcases hm.1.eq_or_lt with h|h
  · simpa [MassBound.factor,← h] using hx
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos h)
    (mul_nonneg (MassBound.complement hm.1 hm.2) hx.le)

theorem product (cut : Paper.Lattice N) (hm : m ∈ Icc (0:ℝ) 1) :
    reference cut m ^ 4 = ∏ p : Component N, MassBound.factor m (eigen p.1) := by
  have hp := MassBound.physical_weight cut _ trivial_regular m
  change ‖(gram cut m).det‖ = reference cut m ^ 4 at hp
  rw [← hp,determinant,← Complex.ofReal_prod]
  exact Complex.norm_of_nonneg (Finset.prod_nonneg fun p _ =>
    (factor_pos hm (Propagator.eigen_pos p.1)).le)

theorem exact_log (cut : Paper.Lattice N) (hm : m ∈ Icc (0:ℝ) 1) :
    Real.log (reference cut m) =
      3 * ∑ k : Paper.Lattice N, Real.log (MassBound.factor m (eigen k)) := by
  have he := congrArg Real.log (product cut hm)
  rw [Real.log_pow,Real.log_prod (fun p _ => (factor_pos hm (Propagator.eigen_pos p.1)).ne'),
    ComplexLink.repeat_spin (fun k => Real.log (MassBound.factor m (eigen k)))] at he
  norm_num at he
  linarith only [he]

end ChargeLimit.Brillouin
