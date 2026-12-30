import ChVBorel
import ChVShift

/-!
# Bounded Borel functions act on the smooth domain and preserve the dotted kernel
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace ChiralValues
variable {T : Theory}

open GoT.BorelCalculus

theorem move_read (B : T.U.BorelCalculus) {f} (h : BddSymbol f) (x : E4) (v : T.H) :
    B.read f (T.U.trans x v) = T.U.trans x (B.read f v) := by
  have e : (fun p => f p * character x p) = fun p => character x p * f p :=
    funext fun _ => mul_comm _ _
  rw [← B.trans,← B.trans,← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,
    ← B.mul _ _ h (character_bdd x),← B.mul _ _ (character_bdd x) h,e]

def domain (B : T.U.BorelCalculus) (f : E4 → ℂ) (h : BddSymbol f) :
    Module.End ℂ T.U.smooth where
  toFun v := ⟨_,preserves (move_read B h) v⟩
  map_add' _ _ := Subtype.ext (map_add (B.read f) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (B.read f) _ _)

theorem realizes (B : T.U.BorelCalculus) : ∃ D, Realizes B D := by
  classical
  refine ⟨fun f => if h : BddSymbol f then domain B f h else 0,?_⟩
  intro f h v
  simp only [dif_pos h]
  rfl

theorem closed_read (s : Seed T) (d : ChargeLift.Data T) {B : T.U.BorelCalculus}
    {D : (E4 → ℂ) → Module.End ℂ T.U.smooth} (j : Realizes B D)
    {f} (h : BddSymbol f) {v : T.U.smooth} (k : Closed T v) : Closed T (D f v) := by
  intro a
  apply Move.ext_weak
  intro w
  rw [d.star,j _ h,Submodule.coe_zero,inner_zero_right,neg_eq_zero]
  apply symbol_zero B h
  intro x
  have u := d.star a (T.U.move x v) w
  rw [closed_move s d k,Submodule.coe_zero,inner_zero_right,eq_neg_iff_add_eq_zero,
    zero_add] at u
  exact u

theorem symbols : SymbolClaim := by
  intro T s d
  refine ⟨Proof.BorelCalculus (Proof.VectorMeasure Proof.SymbolBound) T.H T.U s.spectrum,?_⟩
  intro B
  obtain ⟨D,j⟩ := realizes B
  exact ⟨D,j,fun _ h _ k => closed_read s d j h k⟩

#print axioms ChiralValues.move_read
#print axioms ChiralValues.domain
#print axioms ChiralValues.realizes
#print axioms ChiralValues.closed_read
#print axioms ChiralValues.symbols
end ChiralValues
