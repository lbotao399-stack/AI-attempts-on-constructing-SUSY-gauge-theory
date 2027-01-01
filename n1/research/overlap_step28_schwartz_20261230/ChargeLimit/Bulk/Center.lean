import ChargeLimit.Bulk.Dirac

/-! Lower bound for the absolute free determinant from the uniform second moment of an inverse column. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Matrix
open VectorLoop.FiniteDet (slot)
open VectorLoop.WindowBound (slot_bound)
open ComplexLink (Patch block)
open Chart.Coordinates (vector vector_bound)
variable {N : ℕ+} {cut : Lattice N} {A : Tree.Links N} {z : ℂ}
  {P : Patch} {u r : ℝ} {F G H : FieldOp N}

lemma green_size (cut : Lattice N) :
    Pressure.size (Propagator.green cut) ≤ Fintype.card (Component N) * (24:ℝ)^2 := by
  have hu (p : Component N) :
      Minor.energy ((Propagator.green cut).col p) ≤ (24:ℝ)^2 :=
    (Propagator.uniform cut p).2
  simpa [Pressure.size] using Finset.sum_le_sum (s:=Finset.univ) fun p _ => hu p

lemma green_det (cut : Lattice N) :
    ‖(Propagator.green cut).det‖ ≤ (Real.exp 3450)^(N.val^4) := by
  refine (Pressure.det_exp _).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp,Nat.cast_pow]
  have hh := green_size cut
  rw [Pressure.dimension] at hh ⊢
  linarith only [hh]

lemma flat_lower (cut : Lattice N) :
    Real.exp (-3450)^(N.val^4) ≤ ‖(Propagator.flat cut).det‖ := by
  have he := congrArg (fun A : FieldOp N => ‖A.det‖) (Propagator.cancels cut)
  simp only [det_mul,norm_mul,det_one,norm_one] at he
  rw [Real.exp_neg,inv_pow,inv_le_iff_one_le_mul₀ (by positivity),mul_comm]
  exact he.symm.le.trans (mul_le_mul_of_nonneg_right (green_det cut) (norm_nonneg _))

def count (N : ℕ+) := N.val^4
lemma count_pos (N : ℕ+) : 0 < count N := pow_pos N.pos _

def bareDet (cut : Lattice N) (A : Tree.Links N) (z : ℂ) :=
  (Relative.dirac (ComplexLink.wilson cut A z)).det

lemma center (cut : Lattice N) (A : Tree.Links N) :
    Real.exp (-3450)^count N ≤ ‖bareDet cut A 0‖ := by
  rw [bareDet,ComplexLink.wilson_zero,Relative.cold]
  exact flat_lower cut

end ChargeLimit.Bulk
