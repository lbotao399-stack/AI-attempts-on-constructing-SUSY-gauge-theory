import PairedWords.LinkPlane
import PairedWords.OrderedTests
import XuGap.ActualU2OriginalDenominator

/-! Use the massless physical denominator of U01 and its orientation theorem of U02 exactly once. -/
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

def denominatorA (tr : Trajectory) (i N : ℕ) : ℂ :=
  denominator (n := tr.size i N) (tr.β i N) 0

def rawA (D : Notes tr) (i N : ℕ) (w : Word) : ℂ :=
  ∫ U : Config (tr.size i N), (gaugeDensity (tr.β i N) U : ℂ) *
    berezin U 0 ((w.map fun r => atMark D i N r.1 r.2 U).prod) ∂linkMeasure (tr.size i N)

theorem word_ratio (D : Notes tr) (i N : ℕ) (w : Word) :
    wordO D.R D.z i N w = rawA D i N w / denominatorA tr i N := rfl

theorem denominatorA_pos (tr : Trajectory) (i N : ℕ) :
    0 < (denominatorA tr i N).re :=
  XuGap.actualU2_original_denominator_positive
    ⟨tr.lattice i N,tr.a N,tr.a_pos N,tr.β i N,tr.β_nonneg i N⟩

theorem denominatorA_real (tr : Trajectory) (i N : ℕ) :
    denominatorA tr i N = ((denominatorA tr i N).re : ℂ) := by
  refine Complex.ext ?_ ?_
  · rfl
  exact XuGap.actualU2_original_denominator_real
    ⟨tr.lattice i N,tr.a N,tr.a_pos N,tr.β i N,tr.β_nonneg i N⟩

theorem denominatorA_nz (tr : Trajectory) (i N : ℕ) : denominatorA tr i N ≠ 0 := by
  intro e
  have h := denominatorA_pos tr i N
  rw [e,Complex.zero_re] at h
  exact (lt_irrefl _ h)

#print axioms PairedWords.denominatorA
#print axioms PairedWords.rawA
#print axioms PairedWords.word_ratio
#print axioms PairedWords.denominatorA_pos
#print axioms PairedWords.denominatorA_real
#print axioms PairedWords.denominatorA_nz

end PairedWords
end
