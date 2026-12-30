import PairedWords.Original
import PairedWords.HighPlane
import PairedWords.Diagonal

/-! Normalize by the actual one-vacuum physical partition function, without dividing by the comparison vacuum. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.ChargeWitness
variable {tr : Trajectory} {k : ℕ}
variable {D : Notes tr} {i : ℕ} {μ : Fin 4} {δ : ℝ} {p q u v w : Word} {A : Set Label}
open TwistedVacuum

structure Plane (tr : Trajectory) (i N : ℕ) (μ : Fin 4) (k : ℕ) where
  sample : Experiment (tr.size i N) (μ - 1) (Fin k)
  scale : ℝ
  positive : 0 < scale

variable {N : ℕ} (P : Plane tr i N μ k)

def Plane.raw : Matrix (Fin k) (Fin k) ℂ :=
  fun x y => (P.scale : ℂ) * P.sample.numerator x y

def Plane.matrix : Matrix (Fin k) (Fin k) ℂ :=
  fun x y => P.raw x y / denominatorA tr i N

theorem Plane.expanded (hn : EvenBox (tr.size i N)) (x y : Fin k) :
    letI := P.sample.finite
    P.raw x y = (P.scale : ℂ) * highIntegral hn P.sample.full
      (P.sample.read x) (P.sample.read y) P.sample.β P.sample.u P.sample.m := by
  letI := P.sample.finite
  rw [Plane.raw,high_entry hn]

theorem Plane.gram (hn : EvenBox (tr.size i N)) : Gram P.matrix := by
  have hr : Gram P.raw := (P.sample.positive hn).scale P.positive.le
  unfold Plane.matrix
  rw [denominatorA_real tr i N]
  exact hr.divide (denominatorA_pos tr i N)

open scoped ComplexOrder in
theorem Plane.psd (hn : EvenBox (tr.size i N)) : P.matrix.PosSemidef :=
  (gram_iff _).mp (P.gram hn)

def shiftMatrix (D : Notes tr) (i N : ℕ) (μ : Fin 4) (w : Fin k → Word) :
    Matrix (Fin k) (Fin k) ℂ :=
  fun x y => wordO D.R D.z i N (shiftList (delta tr μ N) (doubled D μ (w x) (w y)))

def rawMatrix (D : Notes tr) (i N : ℕ) (μ : Fin 4) (w : Fin k → Word) :
    Matrix (Fin k) (Fin k) ℂ :=
  fun x y => rawA D i N (shiftList (delta tr μ N) (doubled D μ (w x) (w y)))

theorem compare_raw {w : Fin k → Word} {x y : Fin k} {r : ℝ}
    (h : ‖rawMatrix D i N μ w x y - P.raw x y‖ ≤ r * ‖denominatorA tr i N‖) :
    ‖shiftMatrix D i N μ w x y - P.matrix x y‖ ≤ r := by
  change ‖rawMatrix D i N μ w x y / denominatorA tr i N - P.raw x y / denominatorA tr i N‖ ≤ _
  rw [← sub_div,norm_div,div_le_iff₀ (norm_pos_iff.mpr (denominatorA_nz tr i N))]
  exact h

theorem Plane.diagonal {x : Fin k} {r : ℝ}
    (h : ‖P.raw x x‖ ≤ r * ‖denominatorA tr i N‖) :
    ‖P.matrix x x‖ ≤ r := by
  change ‖P.raw x x / denominatorA tr i N‖ ≤ _
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (denominatorA_nz tr i N))]
  exact h

#print axioms PairedWords.Plane
#print axioms PairedWords.Plane.raw
#print axioms PairedWords.Plane.matrix
#print axioms PairedWords.Plane.expanded
#print axioms PairedWords.Plane.gram
#print axioms PairedWords.Plane.psd
#print axioms PairedWords.shiftMatrix
#print axioms PairedWords.rawMatrix
#print axioms PairedWords.compare_raw
#print axioms PairedWords.Plane.diagonal

end PairedWords
end
