import LevelFlow.Basis

/-! The actual map can be compared on a fixed finite list at each weight, without changing the order of the two limits. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
namespace LevelFlow

open scoped Classical
variable {tr : Trajectory} {R : Renormalization tr} {d i N : ℕ} {C : Chart d}

def Supplied (R : Renormalization tr) : Prop :=
  ∀ d, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    ∃ C : Chart d, C.good ∧ ∀ k, recorded R i N C (roster d k)

theorem Supplied.equiv (u : Supplied R) :
    NullTwist.equivariant R (NullTwist.tails tr) := by
  apply WeightTurn.by_weight.mpr
  intro m v p
  filter_upwards [u m] with j a
  filter_upwards [a] with n b
  obtain ⟨W,g,h⟩ := b
  exact local_error g ((fixed_iff g).mpr h) p

theorem Supplied.exterior (u : Supplied R) (G : Set Label) :
    NullTwist.exteriorTest R G := u.equiv.on_generators G

theorem released {s : WeightTurn.Region} (r : WeightTurn.Release s)
    (f : ∀ m j n, s m j n → ∃ W : Chart m, W.good ∧ records R j n W) :
    Supplied R := by
  intro m
  filter_upwards [r m] with j a
  filter_upwards [a] with n b
  obtain ⟨W,g,h⟩ := f m j n b
  exact ⟨W,g,(fixed_iff g).mp h⟩

theorem delayed (period : ℕ → ℕ) (cutoff : ℕ → ℕ → ℕ)
    (f : ∀ m j n, period m ≤ j → cutoff m j ≤ n →
      ∃ W : Chart m, W.good ∧ records R j n W) : Supplied R :=
  released (WeightTurn.delayed period cutoff) (fun m j n e => f m j n e.1 e.2)

open LatticeDag

theorem applied {P : LatticeGap.Programme} {D : BoundsSplit.Notes P.tr}
    {o : Ordered.Fields P} (u : Supplied o.R0) :
    ChargeTwo P D.G (zeroWords o) :=
  NullTwist.exterior_charge (D := D) (o := o) (u.exterior D.G)

end LevelFlow

#print axioms LevelFlow.Supplied.equiv
#print axioms LevelFlow.Supplied.exterior
#print axioms LevelFlow.released
#print axioms LevelFlow.delayed
#print axioms LevelFlow.applied
