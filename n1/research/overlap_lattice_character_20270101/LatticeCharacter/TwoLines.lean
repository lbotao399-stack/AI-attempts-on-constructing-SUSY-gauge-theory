import LatticeCharacter.PhysicalLine

/-! Two line directions decouple the two independent complex spin factors. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix InnerProductSpace
open GoT GoT.Theory GoT.WardLib LatticeGap LatticeDag.FieldNodes
namespace LatticeCharacter

theorem axes (b : Bool) (v w : ℂ) :
    (shear b v,shear b w) =
      line b 1 ((v + w) / 2) * line b Complex.I ((w - v) * Complex.I / 2) := by
  rw [line,line,Prod.mk_mul_mk,← shear_add,← shear_add,map_one,Complex.conj_I]
  congr 2
  · linear_combination -(w - v) / 2 * Complex.I_sq
  · linear_combination (w - v) / 2 * Complex.I_sq

variable {T : Theory} {c : Module.End ℂ T.L}

theorem twist_mul (x y : SL2 × SL2) (hx : twisted T c x = c) (hy : twisted T c y = c) :
    twisted T c (x * y) = c := by
  change T.rot x⁻¹ * c * T.rot x = c at hx
  rw [twisted,mul_inv_rev,map_mul,map_mul,mul_assoc (T.rot y⁻¹),← mul_assoc,
    mul_assoc (T.rot y⁻¹),hx]
  exact hy

theorem two_shears (d : LabelSpaces T) (r : LabelRotations T) (f : Fields T)
    (l : Relativity T) (inj : FieldInjective T)
    (hc : ∀ V, c (T.star V) = T.star (c V)) (p : Preserves T c) (onto : Surjective c)
    (b : Bool) (v w : ℂ) : twisted T c (shear b v,shear b w) = c := by
  rw [axes]
  exact twist_mul _ _ (line_fixed d r f l inj hc p onto _ _ _)
    (line_fixed d r f l inj hc p onto _ _ _)

end LatticeCharacter

#print axioms LatticeCharacter.axes
#print axioms LatticeCharacter.twist_mul
#print axioms LatticeCharacter.two_shears
