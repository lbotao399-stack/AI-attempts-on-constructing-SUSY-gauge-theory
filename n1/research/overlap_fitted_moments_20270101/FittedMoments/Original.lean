import FittedMoments.Estimate

/-! The exact signed input on the given map. With no matching assumption only the leakage of that map remains. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory
open LatticeGap LatticeDag LatticeDag.Ordered
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open OrderedIndex
open TwistedVacuum SeaDisk
open scoped ComplexOrder
open BoundaryWords ThermalWords PairedWords
open LatticeDag.Compact LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Xi
open LatticeGap.Xi
open OddVacuum
namespace FittedMoments

open LatticeCharacter

variable {tr : Trajectory} {P : Programme} {o : Ordered.Fields P} {G : Set Label}

theorem selected (h : Scan P.tr) (s : Selection P.R) (R : Renormalization P.tr) (w : Word) :
    Tiny fun i N => remainder R (s.p i) (s.c N) w := by
  intro ε e
  filter_upwards [s.hp.tendsto_atTop.eventually (estimate h R w)] with i t
  exact s.hc.tendsto_atTop.eventually (t.eventually (gt_mem_nhds e))

theorem supply (h : Scan P.tr) (m : Late o.R0 G) : Relative o G := by
  apply (Relative.matched m).mpr
  intro s k _ V f _ _ _ _
  exact selected h s o.R0 (packet V f)

theorem leakage_iff (h : Scan P.tr) :
    Relative o G ↔ ChargeTwo P G (leakage o.R0) := by
  rw [relative_iff,exact_test]
  constructor
  · intro t s k a V f z e b q
    have v := t s k a V f z e b q
    have r := selected h s (projectMap o.R0) (packet V f)
    refine (v.add r.neg).congr ?_
    intro i N
    change OrderedIndex.residual o.R0 (s.p i) (s.c N) (packet V f) +
      -remainder (projectMap o.R0) (s.p i) (s.c N) (packet V f) = leakage o.R0 (s.p i) (s.c N) (packet V f)
    rw [OrderedIndex.residual,add_neg_cancel_right]
  · intro t s k a V f z e b q
    exact (t s k a V f z e b q).add (selected h s (projectMap o.R0) (packet V f))

end FittedMoments

#print axioms FittedMoments.selected
#print axioms FittedMoments.supply
#print axioms FittedMoments.leakage_iff
