import NativeFlow.StartOutput

/-! The birth level q + 2 K is fixed before the period and cutoff limits. Compare exactly the fields used at those periods and cutoffs. -/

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

variable {tr : Trajectory} {w : Width}
variable {D : Renormalization tr} {base q K : ℕ → ℕ}

def Fixed (D : Renormalization tr) (w : Width) (base q K : ℕ → ℕ) :=
  ∀ d, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    ∃ H : History tr w d (base d) (q d) (q d + 2 * K d) N, PhysicalTurn H ∧
      ∀ k, integrated H.weighted D i (roster d k)

theorem Fixed.matched (h : Fixed D w base q K) :
    Matched D w base q (fun d => q d + 2 * K d) := by
  intro d
  filter_upwards [h d] with i u
  filter_upwards [u] with N b
  obtain ⟨H,c,m⟩ := b
  exact ⟨H.weighted,c.rotates,fun k =>
    (integrated_iff _ c.rotates.1 (roster_pure d k)).mp (m k)⟩

theorem Fixed.exterior (h : Fixed D w base q K) (G : Set Label) :
    NullTwist.exteriorTest D G :=
  h.matched.turn G

open LatticeDag

theorem Fixed.charge {P : LatticeGap.Programme} {B : BoundsSplit.Notes P.tr}
    {o : Ordered.Fields P} (h : Fixed o.R0 w base q K) :
    ChargeTwo P B.G (zeroWords o) :=
  charge_test (B := B) (o := o) h.matched

end NativeFlow

#print axioms NativeFlow.Fixed.matched
#print axioms NativeFlow.Fixed.exterior
#print axioms NativeFlow.Fixed.charge
