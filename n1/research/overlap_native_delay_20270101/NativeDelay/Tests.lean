import NativeDelay.Panels
import NativeDelay.Symmetric
import NativeBound.Supply

/-! Put the measured test on the actual history before grouping the periods. Each cell uses the same placed start throughout. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
open NativeBound
namespace NativeDelay

open WeightTurn Recon.Quarter
variable {tr : Trajectory} {P : Panels tr} {D : Renormalization tr}
  {d i N : ℕ} {v : Label}

def tested (P : Panels tr) : Region := fun d i N =>
  ∃ u : cells P d i N, PhysicalTurn ((P d i).run d i N u)

def Active (P : Panels tr) :=
  ∀ d, ∀ᶠ i in atTop, ∀ᶠ N in atTop, tested P d i N

theorem Active.live (a : Active P) : WeightTurn.Release (cells P) := by
  intro d
  filter_upwards [a d] with i h
  filter_upwards [h] with N e
  exact e.choose

theorem Active.test (a : Active P) : Holds (cells P) (tested P) := by
  intro d
  filter_upwards [a d] with i h
  filter_upwards [h] with N e
  exact fun _ => e

theorem at_cell (p : PureWeight d v) (a : tested P d i N) (γ : List (Fin 4)) :
    rawQuarter (actual P d v i N γ) = actual P d (lQuarter v) i N γ := by
  obtain ⟨u,g⟩ := a
  change rawQuarter ((P d i).rows d v i N γ) = (P d i).rows d (lQuarter v) i N γ
  rw [(P d i).on u,(P d i).on u]
  exact ((P d i).run d i N u).weighted.symmetry g.rotates p γ

theorem Checked.aligned (a : Checked P) (t : Active P) :
    ∃ b, ∀ B, Lift B → ∃! D : Renormalization tr,
      fam D = WeightTurn.combine (switched (restrict (cells P) b) (actual P) B) ∧
      Implements D (cells P) (actual P) ∧ Aligned D := by
  obtain ⟨c,e,h⟩ := a.prices.unique t.test
  refine ⟨c,fun B j => ?_⟩
  obtain ⟨R,⟨r,l⟩,k⟩ := h B j
  have u := (glued_turn j r).mpr fun _ _ p i N q => at_cell p (e _ i N q)
  exact ⟨R,⟨r,l,u⟩,fun _ y => k _ ⟨y.1,y.2.1⟩⟩

end NativeDelay

#print axioms NativeDelay.Active.live
#print axioms NativeDelay.Active.test
#print axioms NativeDelay.at_cell
#print axioms NativeDelay.Checked.aligned
