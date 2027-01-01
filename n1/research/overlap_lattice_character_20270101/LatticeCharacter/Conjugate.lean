import LatticeCharacter.Norm
import LatticeCharacter.Transport
import LatticeCharacter.Orbit

/-! The physical Lorentz action preserves the norm for the conjugated character. Both spin factors can then vary polynomially. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix InnerProductSpace
open GoT GoT.Theory GoT.WardLib LatticeGap LatticeDag.FieldNodes
namespace LatticeCharacter

open LatticeDag.Sectors

variable {T : Theory} {c : Module.End ℂ T.L}

def twisted (T : Theory) (c : Module.End ℂ T.L) (g : SL2 × SL2) : Module.End ℂ T.L :=
  T.rot g⁻¹ * c * T.rot g

def lorPair (A : SL2) : SL2 × SL2 := (A, Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A)

theorem twisted_one (c : Module.End ℂ T.L) : twisted T c 1 = c := by
  rw [twisted,inv_one,map_one,one_mul,mul_one]

theorem turn_twice (A : SL2) (w : List (T.L × Test)) :
    turn T A⁻¹ (replace c (turn T A w)) = replace (twisted T c (lorPair A)) w := by
  have e : lorPair A⁻¹ = (lorPair A)⁻¹ := Prod.ext rfl (map_inv _ _)
  simp only [LatticeDag.Sectors.turn,replace,List.map_map,Function.comp_def,pullback_cancel]
  refine List.map_congr_left fun p _ => ?_
  change (T.rot (lorPair A⁻¹) (c (T.rot (lorPair A) p.1)),p.2) = _
  rw [e]
  rfl

theorem twist_norm (r : Relativity T) (h : Fields T)
    (hc : ∀ V, c (T.star V) = T.star (c V)) (p : Preserves T c)
    (A : SL2) {w : List (T.L × Test)} (hw : compact w) :
    ‖(state T (replace (twisted T c (lorPair A)) w) : T.H)‖ = ‖(state T w : T.H)‖ := by
  rw [← turn_twice,turn_norm r,preserves_norm h hc p (turn_compact A hw),turn_norm r]

theorem twist_curve (d : LabelSpaces T) (r : LabelRotations T) {A B : ℂ → SL2}
    (a : Entries A) (b : Entries B) (a' : Entries (fun z => (A z)⁻¹))
    (b' : Entries (fun z => (B z)⁻¹)) (V : T.L) :
    Curve (fun z => twisted T c (A z,B z) V) :=
  ((orbit d r a b V).linear c).apply (fun z => T.rot ((A z)⁻¹,(B z)⁻¹)) (orbit d r a' b')

end LatticeCharacter

#print axioms LatticeCharacter.twisted_one
#print axioms LatticeCharacter.turn_twice
#print axioms LatticeCharacter.twist_norm
#print axioms LatticeCharacter.twist_curve
