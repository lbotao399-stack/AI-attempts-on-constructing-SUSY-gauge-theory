import NativeFlow.Local
import NativeFlow.Products

/-! Apply at the very same family of fields as the consumer. The raw starting date can precede the lattice cutoff. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open VisibleFlow
namespace NativeFlow

variable {tr : Trajectory} {s t i N r q : ℕ}
variable {w : Width} {d : ℕ}
variable {D : Renormalization tr}

def Matched (D : Renormalization tr) (w : Width) (r q t : ℕ → ℕ) :=
  ∀ d, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    ∃ H : History tr w d (r d) (q d) (t d) N, H.rotates ∧ correct H D i

variable {base fitAt startAt : ℕ → ℕ}

theorem Matched.fields (m : Matched D w base fitAt startAt) :
    NullTwist.equivariant D (NullTwist.tails tr) := by
  apply WeightTurn.by_weight.mpr
  intro d v p
  filter_upwards [m d] with i u
  filter_upwards [u] with N k
  obtain ⟨H,h,b⟩ := k
  exact local_turn H h b p

theorem Matched.turn (m : Matched D w base fitAt startAt) (G : Set Label) :
    NullTwist.exteriorTest D G := m.fields.on_generators G

open LatticeDag

theorem charge_test {P : LatticeGap.Programme} {B : BoundsSplit.Notes P.tr}
    {o : Ordered.Fields P} (m : Matched o.R0 w base fitAt startAt) :
    ChargeTwo P B.G (zeroWords o) :=
  NullTwist.exterior_charge (D := B) (o := o) (m.turn B.G)

end NativeFlow

#print axioms NativeFlow.Matched.fields
#print axioms NativeFlow.Matched.turn
#print axioms NativeFlow.charge_test
