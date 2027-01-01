import ColumnTwist.Original
import ColumnTwist.Rotation
import ColumnTwist.Flags
import ColumnTwist.Family
import ColumnTwist.Visible
import WeightTurn.Supply

/-! Combine the all-rank character and the Wick start in the actual ordered site reading, without a choice of overlap normalization. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace ColumnTwist

open LatticeGap (Raw Label polyAt)
open LatticeCharacter MeasureTheory

variable {Ω Q : Type} [MeasurableSpace Ω] [Fintype Q] [DecidableEq Q]
    (μ : Measure Ω) (S : Ω → Stencil Q)
    {J : Label →ₗ[ℂ] Raw} (s : WeightTurn.Lift J)
    (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)

include s

theorem ordered_start (h : gaugeDensity r.beta U ≠ 0)
    {K : Mat (State (Slot r.geometry.n))} (hk : K ∈ Submodule.span ℂ (Set.range (basisKet r U)))
    (a : ℝ) (x : Site r.geometry.n) (V : Label) :
    at_bra r K (polyAt a U x (field (averaged μ S) J (lQuarter V))) =
      at_bra r K (polyAt a U x (field (averaged μ S) J V)) := by
  rw [label_turn (cover_balance μ S) s]
  exact original_site r U h hk _ _ _

theorem ordered_vanish (h : gaugeDensity r.beta U ≠ 0)
    {K : Mat (State (Slot r.geometry.n))} (hk : K ∈ Submodule.span ℂ (Set.range (basisKet r U)))
    (a : ℝ) (x : Site r.geometry.n) {V : Label} {z : ℂ}
    (hz : z ≠ 1) (e : lQuarter V = z • V) :
    at_bra r K (polyAt a U x (field (averaged μ S) J V)) = 0 := by
  have b := ordered_start μ S s r U h hk a x V
  rw [e,map_smul,map_smul] at b
  unfold at_bra at b
  rw [map_smul,map_smul,smul_mul_assoc,map_smul,smul_eq_mul] at b
  by_contra c
  exact hz ((mul_eq_right₀ c).mp b)

end ColumnTwist

#print axioms ColumnTwist.ordered_start
#print axioms ColumnTwist.ordered_vanish
