import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.Matrix.Notation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card

/-! Exact literal spin table from #1832 native LatticeDag.Symmetry.spinTable
(Git ab627af09169a870825240090370ac80d22e96d3), independently bound
to C γ by its checked theorem spin_table. This file proves finite
Gaussian-integer canonical *even* pair coordinates, not an odd
field phase, an actual numerical matrix generation or OS positivity. -/
open scoped BigOperators Matrix
namespace LatticeGap.FilledWeightThreeCanonicalReflection

def spinTable : Fin 4 → Fin 4 → Fin 4 → GaussianInt :=
  ![![![0,0,⟨0,1⟩,0], ![0,0,0,⟨0,-1⟩], ![⟨0,1⟩,0,0,0], ![0,⟨0,-1⟩,0,0]],
    ![![0,0,-1,0], ![0,0,0,-1], ![-1,0,0,0], ![0,-1,0,0]],
    ![![0,0,0,⟨0,-1⟩], ![0,0,⟨0,-1⟩,0], ![0,⟨0,-1⟩,0,0], ![⟨0,-1⟩,0,0,0]],
    ![![0,0,0,-1], ![0,0,1,0], ![0,1,0,0], ![-1,0,0,0]]]

def first : Fin 6 → Fin 4 := ![0,0,0,1,1,2]
def second : Fin 6 → Fin 4 := ![1,2,3,2,3,3]

/-- Reversed row coefficient on the actual six ordered bilinear coordinates. -/
def entry (μ : Fin 4) (i j : Fin 6) : GaussianInt :=
  spinTable μ (second j) (first i) * spinTable μ (first j) (second i) -
  spinTable μ (second j) (second i) * spinTable μ (first j) (first i)

def target : Fin 4 → Fin 6 → Fin 6 :=
  ![![5,1,3,2,4,0], ![5,1,3,2,4,0], ![5,4,2,3,1,0], ![5,4,2,3,1,0]]
def signed : Fin 4 → Fin 6 → GaussianInt :=
  ![![-1,-1,1,1,-1,-1], ![-1,1,1,1,1,-1], ![-1,-1,-1,-1,-1,-1], ![-1,-1,1,1,-1,-1]]

theorem entry_exact : ∀ μ i j, entry μ i j =
    if i = target μ j then signed μ j else 0 := by decide

theorem entry_involution : ∀ μ i j, ∑ a : Fin 6, entry μ i a * entry μ a j =
    if i = j then 1 else 0 := by decide

def contact : Fin 6 → GaussianInt := ![3,0,0,0,0,-3]
theorem contact_reflection : ∀ μ j, ∑ a : Fin 6, contact a * entry μ a j = contact j := by decide

#print axioms LatticeGap.FilledWeightThreeCanonicalReflection.entry_exact
#print axioms LatticeGap.FilledWeightThreeCanonicalReflection.entry_involution
#print axioms LatticeGap.FilledWeightThreeCanonicalReflection.contact_reflection
end LatticeGap.FilledWeightThreeCanonicalReflection
