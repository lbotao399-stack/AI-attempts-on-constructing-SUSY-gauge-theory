import LatticeLinks.Trace
import LatticeLinks.Density
import OrderedIndex.Supply

/-! Ordered zero-mass words in the original vacuum units. Alignment is used only for the vanishing conclusion. -/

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
open LatticeDag.OneMap LatticeDag.Symmetry
namespace LatticeLinks

variable {P : Programme} {o : Ordered.Fields P} {G : Set Label}

theorem charge_iff :
    ChargeTwo P G (zeroWords o) ↔ ChargeTwo P G (leakage o.R0) := by
  have h : OrderedIndex.residual o.R0 = leakage o.R0 := by
    funext i N w
    exact splice_only _ _ _ _
  rw [exact_test,h]

theorem relative : Relative o G ↔ ChargeTwo P G (leakage o.R0) :=
  relative_iff.trans charge_iff

theorem finite_zero (m : Late o.R0 G) {k : ℕ} {V : Fin k → Label} {z : Fin k → ℂ}
    {f : Fin k → GoT.Test} (hf : Sp f) (h : Pure G z V) (hz : (∏ j, z j) = -1) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, zeroWords o i N (packet V f) = 0 := by
  filter_upwards [eventually_equal m hf h hz] with i hi
  filter_upwards [hi] with N hN
  exact hN.trans (no_remainder _ _ _ _)

theorem charge (m : Late o.R0 G) : ChargeTwo P G (zeroWords o) :=
  OrderedIndex.of_support m (support P.tr)

theorem signed (m : Late o.R0 G) : Relative o G := relative_iff.mpr (charge m)

theorem aligned (a : Aligned o.R0) (G : Set Label) : Relative o G :=
  signed (a.late G)

end LatticeLinks

#print axioms LatticeLinks.charge_iff
#print axioms LatticeLinks.relative
#print axioms LatticeLinks.finite_zero
#print axioms LatticeLinks.charge
#print axioms LatticeLinks.signed
#print axioms LatticeLinks.aligned
