import FrameRotations.Complete

/-! Preserving an entire initial segment of averaged maps. Each finite level becomes permanent. There is no common starting index imposed on the countable filtration. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel
namespace FrameRotations

variable {T : Theory} {F : Frame freeM T} {l : LabelRotations T}

variable (A : ∀ n, Level F l n) (i : ℕ)

def Eligible (N : ℕ) :=
  {x : Iso l N // Ready A i N → ∀ v, x.e v = (A N).A i v}

theorem start : Nonempty (Eligible A i 0) := by
  by_cases h : Ready A i 0
  · exact ⟨iso (A 0) (h 0 le_rfl),fun _ _ => rfl⟩
  obtain ⟨x,_,_⟩ := adjacent (N := 0) A
  exact ⟨x,fun a => False.elim (h a)⟩

theorem advance (N : ℕ) (x : Eligible A i N) :
    ∃ y : Eligible A i (N+1), Fits x.val y.val := by
  by_cases h : Ready A i (N+1)
  · have d : Ready A i N := fun n p => h n (p.trans (Nat.le_succ N))
    refine ⟨⟨iso (A (N+1)) (h _ le_rfl),fun _ _ => rfl⟩,fun v u e => ?_⟩
    rw [x.property d v]
    exact compatible (A N) (A (N+1)) i v u e
  obtain ⟨y,t⟩ := continue_iso A x.val
  exact ⟨⟨y,fun a => False.elim (h a)⟩,t⟩

def chain : ∀ N, Eligible A i N
  | 0 => Classical.choice (start A i)
  | N+1 => Classical.choose (advance A i N (chain N))

theorem fits_chain (N : ℕ) :
    Fits (chain A i N).val (chain A i (N+1)).val :=
  (advance A i N (chain A i N)).choose_spec

theorem permanent (N : ℕ) :
    ∀ᶠ j in atTop, ∀ v, (chain A j N).val.e v = (A N).A j v := by
  filter_upwards [ready A N] with j h
  exact (chain A j N).property h

end FrameRotations

#print axioms FrameRotations.start
#print axioms FrameRotations.advance
#print axioms FrameRotations.fits_chain
#print axioms FrameRotations.permanent
