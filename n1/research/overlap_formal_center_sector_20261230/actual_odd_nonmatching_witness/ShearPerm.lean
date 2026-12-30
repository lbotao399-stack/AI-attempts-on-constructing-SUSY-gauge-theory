import SpinDefs
import TwistPath
import ShearTriangle

/-! Oriented signed permutations of the actual integral two-forms.
The 24 rows cover all odd labels other than the three perfect matchings
and the complete graph. In a row, entry i specifies the original axis p i
and whether that shift must be inverted. The last component selects the
target two-form, including the negative 03 entry of the triangle. -/
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
noncomputable section
open YM YM.Lattice YM.CF YM.CF.Lat
namespace Actual1655.EvenFlux

def shearChoice : Label → (Axis → Axis × Bool) × Label
  | (false,false,true,true,false,true) => (![(2,false),(1,true),(3,false),(0,true)],pathLabel)
  | (false,false,true,true,true,false) => (![(1,false),(2,false),(3,false),(0,true)],pathLabel)
  | (false,false,true,true,true,true) => (![(3,false),(0,true),(2,true),(1,false)],triangleLabel)
  | (false,true,false,false,true,true) => (![(3,true),(1,false),(2,false),(0,false)],pathLabel)
  | (false,true,false,true,true,false) => (![(1,false),(3,false),(2,false),(0,false)],pathLabel)
  | (false,true,false,true,true,true) => (![(2,false),(0,false),(1,true),(3,true)],triangleLabel)
  | (false,true,true,false,true,false) => (![(0,false),(2,true),(3,true),(1,false)],pathLabel)
  | (false,true,true,false,true,true) => (![(3,true),(1,false),(2,false),(0,false)],triangleLabel)
  | (false,true,true,true,false,false) => (![(0,false),(3,false),(2,true),(1,false)],pathLabel)
  | (false,true,true,true,false,true) => (![(2,false),(1,true),(3,false),(0,true)],triangleLabel)
  | (true,false,false,false,true,true) => (![(1,false),(0,true),(3,false),(2,true)],pathLabel)
  | (true,false,false,true,false,true) => (![(1,false),(0,true),(2,false),(3,false)],pathLabel)
  | (true,false,false,true,true,true) => (![(1,false),(0,true),(3,false),(2,true)],triangleLabel)
  | (true,false,true,false,false,true) => (![(0,false),(1,false),(3,true),(2,false)],pathLabel)
  | (true,false,true,false,true,true) => (![(3,false),(2,true),(0,false),(1,false)],triangleLabel)
  | (true,false,true,true,false,false) => (![(0,false),(3,false),(1,false),(2,false)],pathLabel)
  | (true,false,true,true,true,false) => (![(1,false),(2,false),(0,true),(3,true)],triangleLabel)
  | (true,true,false,false,false,true) => (![(0,false),(1,false),(2,false),(3,false)],pathLabel)
  | (true,true,false,false,true,false) => (![(0,false),(2,true),(1,false),(3,false)],pathLabel)
  | (true,true,false,true,false,true) => (![(2,false),(3,false),(1,true),(0,false)],triangleLabel)
  | (true,true,false,true,true,false) => (![(1,false),(3,false),(2,false),(0,false)],triangleLabel)
  | (true,true,true,false,false,true) => (![(0,false),(1,false),(2,false),(3,false)],triangleLabel)
  | (true,true,true,false,true,false) => (![(0,false),(2,true),(1,false),(3,false)],triangleLabel)
  | (true,true,true,true,false,false) => (![(0,false),(3,false),(1,false),(2,false)],triangleLabel)
  | _ => (fun i => (i,false),pathLabel)

def shearAxis (l : Label) (i : Axis) := ((shearChoice l).1 i).1
def shearSign (l : Label) (i : Axis) := ((shearChoice l).1 i).2
def shearCanonical (l : Label) := (shearChoice l).2

theorem shear_bijective (l : Label) : Function.Bijective (shearAxis l) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  suffices h : ∀ a b c d e f : Bool, ∀ i j : Axis,
      shearAxis (a,b,c,d,e,f) i = shearAxis (a,b,c,d,e,f) j → i = j by
    exact fun {i j} => h l.1 l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2.1 l.2.2.2.2.2 i j
  decide +kernel

def shearPerm (l : Label) : Equiv.Perm Axis :=
  Equiv.ofBijective _ (shear_bijective l)

theorem shear_positive_perm (l : Label) : SpinPositive (shearPerm l) (shearSign l) := by
  suffices h : ∀ a b c d e f : Bool, let t : Label := (a,b,c,d,e,f)
      SpinPositive (shearPerm t) (shearSign t) by
    exact h l.1 l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2.1 l.2.2.2.2.2
  decide +kernel

set_option synthInstance.maxSize 4096 in
theorem shear_forms (l : Label) (odd : fluxParity l = true)
    (nm : ∀ m : Matching, l ≠ pairedLabel m) (nk : l ≠ (true,true,true,true,true,true)) :
    (shearCanonical l = pathLabel ∨ shearCanonical l = triangleLabel) ∧
    ∀ i j, (if shearSign l i then -1 else 1) * (if shearSign l j then -1 else 1) *
      fluxM l (shearPerm l i) (shearPerm l j) = fluxM (shearCanonical l) i j := by
  suffices h : ∀ a b c d e f : Bool, let t : Label := (a,b,c,d,e,f)
      fluxParity t = true → t ≠ pairedLabel .direct → t ≠ pairedLabel .crossing →
      t ≠ pairedLabel .outside → t ≠ (true,true,true,true,true,true) →
      (shearCanonical t = pathLabel ∨ shearCanonical t = triangleLabel) ∧
      ∀ i j, (if shearSign t i then -1 else 1) * (if shearSign t j then -1 else 1) *
        fluxM t (shearPerm t i) (shearPerm t j) = fluxM (shearCanonical t) i j by
    exact h l.1 l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2.1 l.2.2.2.2.2 odd
      (nm .direct) (nm .crossing) (nm .outside) nk
  decide +kernel

theorem shear_permutation (l : Label) (odd : fluxParity l = true)
    (nm : ∀ m : Matching, l ≠ pairedLabel m) (nk : l ≠ (true,true,true,true,true,true)) :
    ∃ (c : Label) (p : Equiv.Perm Axis) (s : Axis → Bool),
      (c = pathLabel ∨ c = triangleLabel) ∧ SpinPositive p s ∧
      ∀ i j, (if s i then -1 else 1) * (if s j then -1 else 1) *
        fluxM l (p i) (p j) = fluxM c i j := by
  obtain ⟨a,b⟩ := shear_forms l odd nm nk
  exact ⟨shearCanonical l,shearPerm l,shearSign l,a,shear_positive_perm l,b⟩

#print axioms shear_bijective
#print axioms shear_positive_perm
#print axioms shear_forms
#print axioms shear_permutation
end Actual1655.EvenFlux
