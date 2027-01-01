import NativeDelay.Alphabet
import NativeDelay.Reflection
import NativeDelay.Bridge
import FixedWords.Inputs

/-! Replacing either ordered map while keeping exactly the same trajectory, tests and scalar subtractions. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
open NativeBound
namespace NativeDelay

open LatticeGap (Factor wordWeight polyDim)
open LatticeDag.Symmetry (coeffL)
open WeightTurn
variable {tr : Trajectory} {s : ℕ → ℕ → Prop} {J : Columns} {d i N : ℕ} {v : Label}
variable {E : Region} {b : ℕ → Delay} {D : Renormalization tr}
variable {r : ℕ} {B : Label →ₗ[ℂ] Raw} {D' : Renormalization tr}
open LatticeDag LatticeDag.Ordered LatticeDag.BoundsSplit GoT
variable {D₀ D₁ : Renormalization (massless tr)}

variable {T : LatticeGap.Programme} {o : Ordered.Fields T} {A : Notes T.tr}
  {R S : Renormalization T.tr}

def replaceMaps (o : Ordered.Fields T) (R S : Renormalization T.tr) :
    Ordered.Fields T := { o with R := R, R0 := S }

theorem contactN (a : Common o.R R) (b : Common o.R0 S)
    (h : FixedWords.ContactN A o) : FixedWords.ContactN A (replaceMaps o R S) :=
  ⟨a.contactN h.massive,b.zero.contactN h.zero⟩

theorem contact (a : Common o.R R) (b : Common o.R0 S)
    (h : Ordered.Contact A o) : Ordered.Contact A (replaceMaps o R S) :=
  ⟨a.contactN h.massive,b.zero.contact h.zero⟩

theorem reflection (b : Common o.R0 S)
    (h : ReflectionPositiveO (o.notes A)) :
    ReflectionPositiveO ((replaceMaps o R S).notes A) :=
  Common.reflection (o.notes A) b.zero h

theorem mass (a : Alphabet o.R R) (b : Alphabet o.R0 S)
    (h : MassComparisonO o.R o.z (o.notes A)) :
    MassComparisonO R o.z ((replaceMaps o R S).notes A) :=
  Alphabet.mass (o.notes A) b.zero a h

theorem many (b : Alphabet o.R0 S)
    (h : ManyFieldsO (o.notes A)) : ManyFieldsO ((replaceMaps o R S).notes A) :=
  Alphabet.many (o.notes A) b.zero h

theorem filled (b : Alphabet o.R0 S)
    (h : FilledCellsO (o.notes A)) : FilledCellsO ((replaceMaps o R S).notes A) :=
  Alphabet.filled (o.notes A) b.zero h

end NativeDelay

#print axioms NativeDelay.contactN
#print axioms NativeDelay.contact
#print axioms NativeDelay.reflection
#print axioms NativeDelay.mass
#print axioms NativeDelay.many
#print axioms NativeDelay.filled
