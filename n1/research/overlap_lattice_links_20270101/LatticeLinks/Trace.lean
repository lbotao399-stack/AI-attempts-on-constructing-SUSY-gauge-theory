import LatticeLinks.Support
import IndexTransport.Support
import OrderedIndex.Escape

/-! All spin choices, discrete trajectories and finite windows. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
open LatticeDag.FieldNodes LatticeDag.Xi PairedWords
open LatticeGap.Xi
open OrderedIndex
namespace LatticeLinks

open IndexTransport

theorem trace_eight (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (g : gaugeDensity r.beta U ≠ 0) (s : Fin 4 → Bool) :
    ∃ k : ℤ, (polarity (kernel U s)).trace = -8 * (k:ℂ) :=
  (multiple r U g s).mp (four r U g)

theorem each (tr : Trajectory) (i N : ℕ) : divisible tr i N :=
  fun U h => four (regulator tr i N) U h

theorem support (tr : Trajectory) : OnSupport tr :=
  Eventually.of_forall fun i => Eventually.of_forall fun N => each tr i N

theorem escape (tr : Trajectory) : Escape tr := (support tr).escape

theorem any_spin (s : Fin 4 → Bool) (tr : Trajectory) (i N : ℕ) :
    TraceTest s tr i N :=
  (same_test s tr i N).mpr (each tr i N)

end LatticeLinks

#print axioms LatticeLinks.trace_eight
#print axioms LatticeLinks.each
#print axioms LatticeLinks.support
#print axioms LatticeLinks.escape
#print axioms LatticeLinks.any_spin
