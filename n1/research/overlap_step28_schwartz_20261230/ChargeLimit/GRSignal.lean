import ChargeLimit.GRPolar
import ChargeLimit.APTone
import ChargeLimit.APPeriodic

/-! Identify the external character with powers of the same site tone as the massless fermion, including lattice wrap. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.RealWave

open Matrix
open FiniteDet
variable {i j : Fin 4} {h m t : ℝ} {d : ℤ} {c : Root} {N : ℕ+}
open scoped ComplexConjugate
open Screening (mesh tone rootOf phaseOf)
open Infrared (z)
variable {a b : Fin 4} {w : Space}

lemma phase_at (N : ℕ+) (j a : Fin 4) (d : ℤ) :
    z 1 (FiniteDet.wave N j d) a = if a = j then rootOf N ^ d else 1 := by
  simp only [z,one_smul]
  change phaseOf ((FiniteDet.wave N j d) a) = _
  rw [FiniteDet.wave,PiLp.smul_apply,smul_eq_mul,Infrared.axis_apply]
  split
  · rw [mul_one,phaseOf,rootOf,phaseOf,← Complex.exp_int_mul]
    push_cast
    rw [mul_assoc]
  simp [phaseOf]

lemma signal_at (N : ℕ+) (j : Fin 4) (d : ℤ) (x : Lattice N) :
    signal (FiniteDet.wave N j d) x = tone (opposite N) j x ^ d := by
  simp only [signal,Dispersion.wave,phase_at]
  rw [Finset.prod_eq_single j]
  · rw [if_pos rfl,tone,← zpow_natCast,← zpow_natCast (rootOf N),zpow_comm]
  · intro a _ h
    simp [h]
  simp

lemma signal_up (N : ℕ+) (j : Fin 4) (d : ℤ) (x : Lattice N) (a : Fin 4) :
    signal (FiniteDet.wave N j d) (x + unitStep a) =
      signal (FiniteDet.wave N j d) x * z 1 (FiniteDet.wave N j d) a := by
  rw [signal_at,signal_at,Screening.tone_step,phase_at]
  split <;> simp [mul_zpow,mul_comm]

lemma conjugate (w : Space) (x : Lattice N) : signal (-w) x = conj (signal w x) := by
  have h := signal_unit w x
  have hn : signal w x ≠ 0 := right_ne_zero_of_mul_eq_one h
  exact mul_right_cancel₀ hn ((signal_neg w x).trans h.symm)

end ChargeLimit.VectorLoop.RealWave
