import NativeFlow.Delivery
import NativeFlow.Placement
import NativeFlow.Power
import NativeFlow.Identification
import NativeFlow.Inversion

/-! Raw placement survives smearing exactly once. Match the chart at the reference and compare at the same lattice site. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open VisibleFlow
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open LatticeGap (polyAt Obs)
namespace NativeFlow

variable {tr : Trajectory} {s t i N r q : ℕ}
variable {w : Width} {d : ℕ}
variable (H : History tr w d r q t N)
variable {D : Renormalization tr} {v : Label}

theorem History.factor_sum (i : ℕ) (v : Label) (f : GoT.Test) (U : Config (tr.size i N)) :
    H.weighted.sumAt i v f U = initialFactor tr q t d • H.sumAt i v f U := by
  rw [← H.weighted.meaning,← H.meaning,H.factor_output,map_smul]

def integrated (D : Renormalization tr) (i : ℕ) (v : Label) :=
  ∃ y, H.chart.meets v y ∧
    fam D v - repeatRow (out tr w N H.terminal d
      ((mesh tr N ^ 4)⁻¹ • (mesh tr r ^ 4 • flowing (H.before ++ H.after) Unit y))) ∈
        NullTwist.kernelAt tr i N

theorem integrated_iff (b : startTest H.initial) (p : WeightTurn.PureWeight d v) :
    integrated H D i v ↔ Fits H D i v := by
  change _ ↔ fam D v - repeatRow (H.native v) ∈ NullTwist.kernelAt tr i N
  constructor
  · rintro ⟨y,e,h⟩
    rw [H.underlying b p e]
    exact h
  · intro h
    have e := (H.solve b p (H.reference v)).mpr rfl
    exact ⟨_,e,by rw [← H.underlying b p e]; exact h⟩

def PhysicalTurn : Prop :=
  startTest H.initial ∧ Samples H.after ∧ levelWords H.terminal d ∧ reflected H.terminal d

theorem PhysicalTurn.rotates {H : History tr w d r q t N} (a : PhysicalTurn H) :
    H.weighted.rotates :=
  H.tests.mpr ⟨a.1,a.2.1,(reflection_iff a.2.2.1).mp a.2.2.2⟩

theorem PhysicalTurn.row {H : History tr w d r q t N} (a : PhysicalTurn H)
    (p : WeightTurn.PureWeight d v) (h : integrated H.weighted D i v)
    (f : GoT.Test) (U : Config (tr.size i N)) :
    exterior _ (D.smear i N v f U) =
      initialFactor tr q t d • exterior _ (H.sumAt i v f U) := by
  rw [((integrated_iff _ a.rotates.1 p).mp h).exterior_value,H.factor_sum,map_smul]

end NativeFlow

#print axioms NativeFlow.History.factor_sum
#print axioms NativeFlow.integrated_iff
#print axioms NativeFlow.PhysicalTurn.rotates
#print axioms NativeFlow.PhysicalTurn.row
