import BoundaryWords.Ratio
import ThermalWords.MeanGram

/-! Absorption within a physical reflected product preserves the entire normalized positive form. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
variable {I : Type} [Fintype I] {X : I → Config n → Obs n} {Y : I → I → Config n → Obs n}

def witnessed (a : Fin 4) (u : ℝ) (b : Bool)
    (X : I → Config n → Obs n) (Y : I → I → Config n → Obs n) : Prop :=
  ∀ i j U, readAt true (Y i j U) U u 0 = readAt b (joined a (X i) (X j) U) U u 0

def readMatrix (a : Fin 4) (β u : ℝ) (d : ℕ) (Y : I → I → Config n → Obs n) :
    Matrix I I ℂ := fun i j => surfaceRead a β u d (Y i j)

def meanMatrix (a : Fin 4) (β u : ℝ) (d : ℕ) (Y : I → I → Config n → Obs n) :
    Matrix I I ℂ := fun i j => surfaceMean a β u d (Y i j)

variable {b : Bool}

omit [Fintype I] in
theorem read_matrix (hn : EvenBox n) (h : witnessed a u b X Y) (β : ℝ) (d : ℕ) :
    readMatrix a β u d Y =
      pairedHeat a b (fun i => absorb a u d (X i)) β u 0 := by
  ext i j
  rw [readMatrix]
  rw [surface_end hn]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  change (gaugeDensity β U:ℂ) * (readAt true (Y i j U) U u 0 * _) =
    (gaugeDensity β U:ℂ) * readAt b (joined a (absorb a u d (X i))
      (absorb a u d (X j)) U) U u 0
  rw [pair_read,h i j U]

theorem mean_positive (hn : EvenBox n) (p : ∀ i, Physical a (X i)) (h : witnessed a u b X Y)
    (hb : 0 ≤ β) (hu : 0 ≤ u) (d : ℕ) : (meanMatrix a β u d Y).PosSemidef := by
  have hp : (readMatrix a β u d Y).PosSemidef := by
    rw [read_matrix hn h]
    exact physical_gram hn b (fun i => absorb_physical (p i) u d) hb hu 0
  obtain ⟨z,hz,e⟩ := path_pos hn a β u d 1
  change surfaceRead a β u d (1 : Config n → Obs n) = (z:ℂ) at e
  apply (gram_iff _).mp
  unfold meanMatrix surfaceMean
  simp only [e]
  exact ((gram_iff _).mpr hp).divide hz

#print axioms BoundaryWords.witnessed
#print axioms BoundaryWords.readMatrix
#print axioms BoundaryWords.meanMatrix
#print axioms BoundaryWords.read_matrix
#print axioms BoundaryWords.mean_positive

end BoundaryWords
end
