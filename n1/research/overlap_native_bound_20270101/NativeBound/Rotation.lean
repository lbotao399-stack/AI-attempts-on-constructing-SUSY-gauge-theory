import NativeBound.Schedule

/-! Finite checks on the very same stencils and histories. Terminal invariance is tested before inserting any powers of the mesh. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
namespace NativeBound

open Recon.Quarter WeightTurn VisibleFlow
open LatticeGap (Factor wordWeight)
open LatticeDag.Symmetry (coeffL)
variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}
variable {A : Design tr}
variable {x : ℝ} {h : ℕ → ℝ}
variable {J : ℕ → ℕ}

def terminalTests (F : Terminal) (d : ℕ) := ∀ n, 0 < n → n ≤ d → ∀ k : Slot n,
  F n (send n (liftAll (takeLabel n (basis n k)))) = inversion (F n (basis n k))

theorem test_iff (F : Terminal) (d : ℕ) : terminalTests F d ↔ reflected F d := by
  constructor
  · intro a n p b v
    rw [← (basis n).sum_equivFun v]
    simp only [map_sum,map_smul,a n p b]
  · exact fun a n p b k => a n p b (basis n k)

def Reads (A : Design tr) := ∀ d, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∃ u : A.live d i N,
  startTest (A.run d i N u).initial ∧ Samples (A.run d i N u).after ∧
    terminalTests (A.run d i N u).terminal d

theorem Schedule.turns (a : Schedule A x h J) (b : Reads A) : Turns A := by
  intro n
  filter_upwards [b n] with i p
  filter_upwards [p] with N q
  obtain ⟨u,y,z,k⟩ := q
  exact ⟨u,y,z,(a.template n).grading u,(test_iff _ _).mp k⟩

theorem Turns.reads (a : Turns A) : Reads A := by
  intro n
  filter_upwards [a n] with i p
  filter_upwards [p] with N q
  obtain ⟨u,y,z,_,k⟩ := q
  exact ⟨u,y,z,(test_iff _ _).mpr k⟩

end NativeBound

#print axioms NativeBound.test_iff
#print axioms NativeBound.Schedule.turns
#print axioms NativeBound.Turns.reads
