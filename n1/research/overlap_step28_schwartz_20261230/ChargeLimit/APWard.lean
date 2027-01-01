import ChargeLimit.APGauge
import ChargeLimit.APKernel

/-! Exact longitudinal Ward cancellation and transverse-minus-longitudinal comparison. -/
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

lemma pure (n : 1 < N.val) (cut : Lattice N) (i : Fin 4) (s : Bool) (t : ℝ) :
    gluinoIntegral cut (Tree.lift (probe i (shape cut i s)) t) 0 0 =
      gluinoIntegral cut 1 0 0 := by
  rw [gauge_eq n,gluino_gauge cut 1 _ trivial_regular,Matrix.mul_zero,Matrix.zero_mul]

theorem longitudinal (n : 1 < N.val) (cut : Lattice N) (i : Fin 4) (s : Bool) :
    waveResponse cut i i s = 0 := by
  simp only [waveResponse,response,Thermal.Vacuum.curvature,Thermal.Vacuum.logPf,pure n]
  simp [show 2 = 1+1 from rfl,iteratedDeriv_succ]

theorem difference (n : 1 < N.val) (cut : Lattice N) (i j : Fin 4) :
    combined cut i j = ∑ p : Lattice N, (branch i j p - branch i i p) := by
  have he : combined cut i i = 0 := by rw [combined,longitudinal n,longitudinal n,add_zero]
  rw [← sub_zero (combined cut i j),← he,modes,modes,← Finset.sum_sub_distrib]
  simp only [add_sub_add_left_eq_sub]

theorem seam (n : 1 < N.val) (cut cut' : Lattice N) (i j : Fin 4) :
    combined cut i j = combined cut' i j := by rw [difference n,difference n]

end ChargeLimit.Screening
