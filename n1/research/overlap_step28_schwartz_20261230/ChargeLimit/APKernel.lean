import ChargeLimit.APSeagull
import ChargeLimit.APHopSlice

/-! The exact two-phase kernel in dimension twelve. -/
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

def kernel (i : Fin 4) (z w : Phase) : ℂ :=
  twoHop z w (strike i z w) (strike i w z)

def waveResponse (cut : Lattice N) (i j : Fin 4) (s : Bool) :=
  response cut (probe i (shape cut j s))

def combined (cut : Lattice N) (i j : Fin 4) :=
  waveResponse cut i j false + waveResponse cut i j true

def branch (i j : Fin 4) (p : Lattice N) :=
  (kernel i (frequency p) (frequency (p + unitStep j)) +
    kernel i (frequency p) (frequency (p - unitStep j))) / 2

lemma single_wave (cut : Lattice N) (i j : Fin 4) (s : Bool) :
    waveResponse cut i j s = ∑ p, (oneHop (frequency p)
      (slice cut (hit cut i (second (shape cut j s))) p p) +
      ∑ q, amp s j p q * amp s j q p * kernel i (frequency p) (frequency q)) := by
  rw [waveResponse,formula (along cut i _)]
  simp only [fun p q => hit_slice cut i _ p q (slice_first s cut j p q),twoHop_smul,kernel]

lemma branches (p : Lattice N) (i j : Fin 4) :
    (∑ q, amp false j p q * amp false j q p * kernel i (frequency p) (frequency q)) +
    (∑ q, amp true j p q * amp true j q p * kernel i (frequency p) (frequency q)) =
    branch i j p := by
  rw [← Finset.sum_add_distrib]
  simp only [← add_mul,transfer]
  simp only [add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,branch]
  ring

theorem modes (cut : Lattice N) (i j : Fin 4) :
    combined cut i j = ∑ p, (sea cut i p + branch i j p) := by
  rw [combined,single_wave,single_wave,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [add_add_add_comm,seagull,branches]

end ChargeLimit.Screening
