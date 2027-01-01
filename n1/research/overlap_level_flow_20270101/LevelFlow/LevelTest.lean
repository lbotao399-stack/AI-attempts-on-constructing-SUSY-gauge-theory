import LevelFlow.Target

/-! A spanning test list at a weight may be chosen separately on each lattice. Its columns must be computed on one shared chart. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
namespace LevelFlow

variable {tr : Trajectory} {R : Renormalization tr} {d i N : ℕ} {C : Chart d}

theorem pure_iff (d : ℕ) (v : Label) : WeightTurn.PureWeight d v ↔ v ∈ Space d :=
  ⟨fun p => ⟨v,p⟩,fun p => homogeneous d ⟨v,p⟩⟩

def records (R : Renormalization tr) (i N : ℕ) (C : Chart d) :=
  ∀ v, WeightTurn.PureWeight d v → recorded R i N C v

theorem by_span (a : C.good) {S : Set Label} (u : Submodule.span ℂ S = Space d)
    (e : ∀ v ∈ S, recorded R i N C v) : records R i N C := by
  have m : Submodule.span ℂ S ≤ (NullTwist.kernelAt tr i N).comap (margin R C) := by
    apply Submodule.span_le.mpr
    intro v k
    have p := (pure_iff d v).mpr (u ▸ (Submodule.subset_span k : v ∈ Submodule.span ℂ S))
    exact (recording a p).mp (e v k)
  rw [u] at m
  intro v k
  exact (recording a k).mpr (m ((pure_iff _ _).mp k))

theorem local_error (a : C.good) (e : records R i N C)
    {v : Label} (p : WeightTurn.PureWeight d v) :
    WeightTurn.discrepancy R v ∈ NullTwist.kernelAt tr i N := by
  rw [error a]
  exact Submodule.sub_mem _
    (NullTwist.kernel_turn tr i N ((recording a p).mp (e v p)))
    ((recording a p.phase).mp (e _ p.phase))

end LevelFlow

#print axioms LevelFlow.pure_iff
#print axioms LevelFlow.by_span
#print axioms LevelFlow.local_error
