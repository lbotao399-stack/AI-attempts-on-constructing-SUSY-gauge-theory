import OddVacuum.Readout
import OddVacuum.Capacity
import OrderedIndex.Relative

/-! The order is chosen before either limiting index. Eventual vanishing for all fixed odd orders is exactly the escape condition. -/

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
namespace OddVacuum

open LatticeCharacter LatticeDag.Compact LatticeDag.BoundsSplit LatticeDag.FieldNodes LatticeDag.Xi
open LatticeGap.Xi

def Silent (tr : Trajectory) : Prop :=
  ∀ j : ℕ, Odd j → ∀ᶠ i in atTop, ∀ᶠ N in atTop, globalMoment (tr.size i N) (tr.β i N) j = 0

theorem escape_iff (tr : Trajectory) : Escape tr ↔ Silent tr := by
  constructor
  · intro e j o
    filter_upwards [e (2*j)] with i hi
    filter_upwards [hi,available tr i j] with N h g
    exact (almost (regulator tr i N) g.1 o g.2.le).mpr h
  · intro s b
    let j := 2*b+1
    have o : Odd j := ⟨b,rfl⟩
    filter_upwards [s j o] with i hi
    filter_upwards [hi,available tr i j] with N h g
    have a := (at_every (regulator tr i N) g.1 o g.2.le).mp h
    exact Eventually.of_forall fun U t u => a U t (u.trans (by unfold j; omega))

theorem exact_supply {P : Programme} {o : Ordered.Fields P} {G : Set Label}
    (m : Late o.R0 G) (h : Silent P.tr) : Relative o G :=
  Relative.of_escape m ((escape_iff _).mpr h)

end OddVacuum

#print axioms OddVacuum.escape_iff
#print axioms OddVacuum.exact_supply
