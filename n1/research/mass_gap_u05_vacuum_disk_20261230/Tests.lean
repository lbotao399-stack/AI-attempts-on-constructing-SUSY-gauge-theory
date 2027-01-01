import SeaDisk.Reflection
import SeaDisk.Monotonicity
import SeaDisk.VolumeCost
import SeaDisk.ThinOrders

/-! The analytic equivalences and three finite consequences on the given regulator. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix BigOperators ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open BoundaryWords ThermalWords PairedWords TwistedVacuum
variable {n : ℕ} [NeZero n] {i j : ℕ} {T R : Obs n}
variable {f g : Slot n → ℂ} {w : List (Slot n)} {k l r : ℕ}
open Polynomial Finset
variable {U : Config n} {z : ℂ} {β : ℝ}
open MeasureTheory XuGap.OriginalMeasure
open scoped ComplexOrder
variable {tr : Trajectory} {a m t u v : ℝ} {d b N : ℕ} {M : ℕ → ℝ}
open LatticeDag.Symmetry LatticeGap.Xi LatticeDag.ChargeWitness

def Equivalence : Prop :=
  ∀ (tr : Trajectory) (i : ℕ),
    (Dyadic tr i ↔ Exclusion tr i) ∧
    (Dyadic tr i ↔ GlobalBound tr i) ∧
    (Dyadic tr i ↔ AllAbsolute tr i) ∧
    (Dyadic tr i ↔ BareTest tr i) ∧
    (Dyadic tr i ↔ Regular tr i) ∧
    (Dyadic tr i ↔ Uniform tr i)

theorem equivalence : Equivalence := by
  intro tr i
  obtain ⟨h,t⟩ := sparse tr i
  exact ⟨h,h.trans (contact_iff tr i).symm,t,dyadic_iff tr i,
    h.trans (regular_iff tr i).symm,h.trans (uniform_iff_exclusion tr i).symm⟩

def PhysicalOrders : Prop :=
  ∀ (n : ℕ) [NeZero n], Even n → ∀ (β : ℝ),
    (∀ (U : Config n) (j : ℕ), 0 ≤ globalWeight β U j ∧
      (globalWeight β U j ≠ 0 →
        ∃ l : ℕ, 2*j + (overlap U).rank = slotCount n + 4*l)) ∧
    (∀ a : ℝ, 0 < a →
      (0 < (pointValue a β 0 (0:Site n) plusRaw).re ↔ RankTwo n)) ∧
    (EvenBox n → ∀ j : ℕ, ((j:ℝ)+1) * (capacity n - j) * (globalMoment n β j).re ≤
      (globalMoment n β (j+2)).re)

theorem physical_orders : PhysicalOrders := by
  intro n _ he β
  refine ⟨fun U j => ⟨global_pos he β U j,fun e => ?_⟩,
    fun _ a => point_iff he a β,fun hn => moment_step hn β⟩
  obtain ⟨_,l,t⟩ := selection he e
  have g := null_rank U
  exact ⟨l,by omega⟩

#print axioms SeaDisk.Equivalence
#print axioms SeaDisk.equivalence
#print axioms SeaDisk.PhysicalOrders
#print axioms SeaDisk.physical_orders

end SeaDisk
end
