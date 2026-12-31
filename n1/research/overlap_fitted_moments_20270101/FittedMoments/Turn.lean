import OddVacuum.Source

/-! Rotating the polynomial before ordering preserves its slot budget and cannot increase the coefficient cost. This also applies to nonconstant functions of the links. -/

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

variable {n d : ℕ} [NeZero n]

theorem turn_weight (P : Obs n) :
    weighted 1 (twist n Complex.I P) ≤ weighted 1 P := by
  conv_lhs => rw [coeff_expansion P,map_sum]
  apply (weighted_sum _ _ _).trans
  conv_rhs => rw [weighted]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [map_smul,weighted_scale,twist_mon Complex.I_ne_zero,weighted_scale,
      norm_zpow,Complex.norm_I,one_zpow,one_mul,weighted_mon]

theorem turn_room {P : Obs n} (h : P ∈ room n d) :
    twist n Complex.I P ∈ room n d := by
  have e : room n d ≤ (room n d).comap (twist n Complex.I).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨l,q,rfl⟩
    change twist n Complex.I (Exchange.mon l) ∈ room n d
    rw [twist_mon Complex.I_ne_zero]
    exact Submodule.smul_mem _ _ (basic q)
  exact e h

end FittedMoments

#print axioms FittedMoments.turn_weight
#print axioms FittedMoments.turn_room
