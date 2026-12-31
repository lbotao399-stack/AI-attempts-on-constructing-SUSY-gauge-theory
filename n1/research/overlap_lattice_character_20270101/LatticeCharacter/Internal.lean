import LatticeCharacter.Generate
import LatticeCharacter.TwoLines

/-! An internal symmetry of compact words commutes with the entire complex spin group. No supersymmetry, scaling limit or irreducibility assumption enters. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix InnerProductSpace
open GoT GoT.Theory GoT.WardLib LatticeGap LatticeDag.FieldNodes
namespace LatticeCharacter

variable {T : Theory} {c : Module.End ℂ T.L}

theorem twist_all (hs : ∀ b v w, twisted T c (shear b v,shear b w) = c)
    (g : SL2 × SL2) : twisted T c g = c := by
  have first (x : SL2) : twisted T c (x,1) = c := by
    apply generate (P := fun A => twisted T c (A,1) = c) _ _ x
    · intro a b ha hb
      simpa only [Prod.mk_mul_mk,one_mul] using twist_mul (a,1) (b,1) ha hb
    · intro b z
      simpa only [shear_zero] using hs b z 0
  have second (x : SL2) : twisted T c (1,x) = c := by
    apply generate (P := fun A => twisted T c (1,A) = c) _ _ x
    · intro a b ha hb
      simpa only [Prod.mk_mul_mk,one_mul] using twist_mul (1,a) (1,b) ha hb
    · intro b z
      simpa only [shear_zero] using hs b 0 z
  obtain ⟨a,b⟩ := g
  simpa only [Prod.mk_mul_mk,one_mul,mul_one] using twist_mul (a,1) (1,b) (first a) (second b)

theorem internal (d : LabelSpaces T) (r : LabelRotations T) (f : Fields T)
    (l : Relativity T) (inj : FieldInjective T)
    (hc : ∀ V, c (T.star V) = T.star (c V)) (p : Preserves T c) (onto : Surjective c)
    (g : SL2 × SL2) (V : T.L) : c (T.rot g V) = T.rot g (c V) := by
  have e := twist_all (two_shears d r f l inj hc p onto) g
  have k := congrArg (fun u => T.rot g * u) e
  simp only [twisted,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul] at k
  exact DFunLike.congr_fun k V

end LatticeCharacter

#print axioms LatticeCharacter.twist_all
#print axioms LatticeCharacter.internal
