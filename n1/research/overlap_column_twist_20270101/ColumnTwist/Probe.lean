import ColumnTwist.Plane
import ColumnTwist.Four

/-! Three identical colour copies of the one-plane pairing in its two orders. Components outside this probe are extended by zero. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace ColumnTwist

open scoped Matrix
open TwistedVacuum (Mat State)

def probePair (z : ℂ) (i j : Letter) : ℂ :=
  if i = .gluino [] 0 ∧ j = .gluino [] 2 then z
  else if i = .gluino [] 2 ∧ j = .gluino [] 0 then -z else 0

def probeRaw := (row true (unit₂ true) * row false (unit₂ false) * ket id X₂) id id
def probeReg :=
  (row (Q:=Bool) true ((1-P₂) *ᵥ unit₂ true) *
    row (Q:=Bool) false (unit₂ false ᵥ* P₂) * ket id X₂ : Mat (State Bool)) id id

theorem probe_values : probeRaw = 1 ∧ probeReg = 1/2 := by
  rw [probeRaw,probeReg,raw,regular _ _ _ _ _ P₂_sq same_plane]
  exact ⟨raw_plane,regular_plane⟩

theorem probe_negative :
    (row false (unit₂ false) * row true (unit₂ true) * ket id X₂) id id = -probeRaw ∧
    (row (Q:=Bool) false (unit₂ false ᵥ* P₂) *
      row (Q:=Bool) true ((1-P₂) *ᵥ unit₂ true) * ket id X₂ : Mat (State Bool)) id id =
      -probeReg := by
  rw [reversed,regular_reverse _ _ _ _ _ P₂_sq same_plane,probeRaw,probeReg,raw,
    regular _ _ _ _ _ P₂_sq same_plane,ket_graph]
  have e : unit₂ false ⬝ᵥ unit₂ true = 0 := by
    simp [unit₂,dotProduct,Fintype.sum_bool]
  simp [e]

theorem probe_test (z : ℂ) : OnTest (copies (probePair z)) z := by
  constructor
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    simp only [copies,probePair] at h
    split_ifs at h with h₀ h₁ h₂
    · rw [h₁.1,h₁.2]; rfl
    · rw [h₂.1,h₂.2]; rfl
    all_goals contradiction
  all_goals intros; simp [copies,probePair,leftA,leftB,rightA]

end ColumnTwist

#print axioms ColumnTwist.probe_values
#print axioms ColumnTwist.probe_negative
#print axioms ColumnTwist.probe_test
