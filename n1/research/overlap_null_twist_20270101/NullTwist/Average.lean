import NullTwist.Spanning

/-! The quarter average changes the map only by allowed errors exactly when the projected generators pass the tests. Specialize to the full separated radical. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open LatticeGap LatticeDag LatticeDag.Ordered LatticeDag.Compact LatticeDag.BoundsSplit
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeCharacter MeasureTheory
open LatticeDag.FieldNodes LatticeDag.Xi PairedWords
open LatticeGap.Xi
open OrderedIndex
open LatticeDag.OneMap LatticeDag.Symmetry
namespace NullTwist

variable {tr : Trajectory} {R S T : Renormalization tr} {G : Set Label}
    {A : Submodule ℂ Fam}

def agrees (A : Submodule ℂ Fam) (S R : Renormalization tr) : Prop :=
  ∀ V, fam S V - fam R V ∈ A

theorem agrees.refl (R : Renormalization tr) (A : Submodule ℂ Fam) : agrees A R R :=
  fun V => by rw [sub_self]; exact zero_mem _

theorem agrees.trans (h : agrees A S R) (g : agrees A R T) : agrees A S T := by
  intro V
  simpa only [sub_add_sub_cancel] using add_mem (h V) (g V)

theorem agrees.average (h : agrees A S R) (g : agrees A T R) :
    agrees A (OrderedIndex.midpoint S T) R := by
  intro V
  have t := mean_mem (h V) (g V)
  rw [one_div] at t
  exact t

theorem agrees.turn (s : Stable A) (h : agrees A S R) :
    agrees A (conjugate S) (conjugate R) := by
  intro V
  have t := s _ (h (lQuarter (lQuarter (lQuarter V))))
  rw [map_sub] at t
  exact t

theorem equivariant.step (h : equivariant R A) : agrees A (conjugate R) R := by
  intro V
  have q := h (lQuarter (lQuarter (lQuarter V)))
  rw [lQuarter_four] at q
  exact q

theorem equivariant.average (h : equivariant R A) (s : Stable A) :
    agrees A (projectMap R) R := by
  have u := h.step
  have v := (u.turn s).trans u
  have w := (v.turn s).trans u
  exact ((agrees.refl _ _).average v).average (u.average w)

theorem agrees.from_aligned (s : Stable A) (h : agrees A S R) (a : Aligned S) :
    equivariant R A := by
  intro V
  have p := s _ (h V)
  rw [map_sub, ← (aligned_iff _).mp a] at p
  simpa only [sub_sub_sub_cancel_left] using sub_mem (h (lQuarter V)) p

theorem average_modulo (s : Stable A) (g : Submodule.span ℂ G = ⊤) :
    onSeeds R G A ↔ agrees A (projectMap R) R :=
  (span_iff g).trans ⟨fun h => h.average s,fun h => h.from_aligned s (aligned_project R)⟩


theorem average_iff (s : Stable A) (g : Submodule.span ℂ G = ⊤) :
    compatible R G A ↔ agrees (radical tr A) (projectMap R) R :=
  average_modulo (stable_radical s) g

end NullTwist

#print axioms NullTwist.agrees.refl
#print axioms NullTwist.agrees.trans
#print axioms NullTwist.agrees.average
#print axioms NullTwist.agrees.turn
#print axioms NullTwist.equivariant.step
#print axioms NullTwist.equivariant.average
#print axioms NullTwist.agrees.from_aligned
#print axioms NullTwist.average_modulo
#print axioms NullTwist.average_iff
