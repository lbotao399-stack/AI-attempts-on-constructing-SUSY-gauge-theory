import ChargeLimit.APInverse

/-! The momentum-space inverse used in the Pfaffian differential. -/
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
open Dispersion (mass sine symbol energy)
variable {z w : Phase}

lemma g_diag (cut : Lattice N) :
    Diagonal cut (D cut)⁻¹ (fun q => spin (g (frequency q))) := by
  intro p q
  have hg : (D cut)⁻¹ * D cut = 1 := Propagator.cancels cut
  have he := (d_diag cut).right_mul (D cut)⁻¹ p q
  rw [hg,s_one] at he
  have ht := congrArg (fun X => X * spin (g (frequency q))) he.symm
  rw [mul_assoc,spin_mul,dg (Propagator.circle q) (gap_pos q).ne',spin_one,
    Matrix.mul_one] at ht
  rw [ht]
  split_ifs <;> simp

lemma g_trace (cut : Lattice N) (U : FieldOp N) :
    ((D cut)⁻¹ * U).trace = ∑ p, (spin (g (frequency p)) * slice cut U p p).trace := by
  rw [s_trace cut]
  simp only [(g_diag cut).left_mul]

lemma g_bubble (cut : Lattice N) (U Z : FieldOp N) :
    ((D cut)⁻¹ * U * ((D cut)⁻¹ * Z)).trace =
      ∑ p, ∑ q, (spin (g (frequency p)) * slice cut U p q *
        (spin (g (frequency q)) * slice cut Z q p)).trace := by
  rw [s_trace cut]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [s_mul,trace_sum]
  simp only [(g_diag cut).left_mul]

end ChargeLimit.Screening
