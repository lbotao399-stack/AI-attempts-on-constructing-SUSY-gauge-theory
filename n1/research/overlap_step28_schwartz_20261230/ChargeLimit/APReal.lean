import ChargeLimit.APWard
import ChargeLimit.APShift

/-! The physical coefficient as a centered second difference of a single real kernel. -/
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
open Dispersion (phase)

def realKernel (i : Fin 4) (p q : Momentum) := (kernel i (phase p) (phase q)).re

def even (f : ℝ → ℝ) (t : ℝ) := (f t + f (-t)) / 2 - f 0

def center (i j : Fin 4) (p : Momentum) :=
  even (fun t => realKernel i p (p + offset j t))

def value (i j : Fin 4) (p : Momentum) (t : ℝ) := center i j p t - center i i p t

def vacuum (cut : Lattice N) (i j : Fin 4) :=
  Thermal.Vacuum.curvature cut (Tree.lift (probe i (cosSite cut j))) +
  Thermal.Vacuum.curvature cut (Tree.lift (probe i (sinSite cut j)))

lemma center_eq (i j : Fin 4) (p : Lattice N) :
    center i j (momentum p) (mesh N) =
      (branch i j p).re - realKernel i (momentum p) (momentum p) := by
  rw [center,even,offset_zero,add_zero,realKernel,realKernel,plus,minus,branch]
  simp [div_eq_mul_inv,frequency]

theorem discrete (n : 1 < N.val) (cut : Lattice N) (i j : Fin 4) :
    vacuum cut i j = ∑ p : Lattice N, value i j (momentum p) (mesh N) := by
  have he := congrArg Complex.re (difference n cut i j)
  simp only [combined,waveResponse,response,Complex.add_re,Complex.ofReal_re,
    Complex.re_sum,Complex.sub_re] at he
  simp only [value,center_eq,sub_sub_sub_cancel_right]
  exact he

end ChargeLimit.Screening
