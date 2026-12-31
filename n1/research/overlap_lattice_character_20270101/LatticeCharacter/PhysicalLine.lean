import LatticeCharacter.Conjugate
import LatticeCharacter.Recognize
import LatticeCharacter.Shears

/-! Only the natural points on the complex line need to be physical Lorentz transformations. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix InnerProductSpace
open GoT GoT.Theory GoT.WardLib LatticeGap LatticeDag.FieldNodes
namespace LatticeCharacter

variable {T : Theory} {c : Module.End ℂ T.L}

theorem inverse_entries (b : Bool) (w : ℂ) :
    Entries (fun z => (shear b (z * w))⁻¹) := by
  simp only [← shear_neg,← mul_neg]
  exact shear_entries b (-w)

def line (b : Bool) (w z : ℂ) : SL2 × SL2 := (shear b (z * w), shear b (z * conj w))

theorem line_physical (b : Bool) (w : ℂ) (n : ℕ) :
    line b w n = lorPair (shear b (n * w)) := by
  simp only [line,lorPair,shear_star,map_mul,map_natCast]

theorem line_zero (b : Bool) (w : ℂ) : line b w 0 = 1 := by
  simp only [line,zero_mul,shear_zero]; rfl

theorem line_fixed (d : LabelSpaces T) (r : LabelRotations T) (f : Fields T)
    (l : Relativity T) (inj : FieldInjective T)
    (hc : ∀ V, c (T.star V) = T.star (c V)) (p : Preserves T c) (onto : Surjective c)
    (b : Bool) (w z : ℂ) : twisted T c (line b w z) = c := by
  let a : ℂ → Module.End ℂ T.L := fun t => twisted T c (line b w t)
  have poly (V) : Curve fun t => a t V :=
    twist_curve d r (shear_entries b w) (shear_entries b (conj w))
      (inverse_entries b w) (inverse_entries b (conj w)) V
  apply label_of_states f inj onto
  intro u hu
  have hn (n : ℕ) : ‖(state T (replace (a n) u) : T.H)‖ = ‖(state T u : T.H)‖ := by
    simp only [a,line_physical]
    exact twist_norm l f hc p _ hu
  have k := state_rigid poly hn z
  simpa only [a,line_zero,twisted_one] using k

end LatticeCharacter

#print axioms LatticeCharacter.inverse_entries
#print axioms LatticeCharacter.line_physical
#print axioms LatticeCharacter.line_zero
#print axioms LatticeCharacter.line_fixed
