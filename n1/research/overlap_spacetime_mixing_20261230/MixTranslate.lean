import MixShift
import GoT.Lib.Deriv

/-!
# Translate a product on the common smooth domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace SpacetimeMixing
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

open GoT.Deriv

def translateWord (T : Theory) (l : List (T.L × Test)) (x : E4) :
    Module.End ℂ T.U.smooth :=
  (l.map fun a => T.field a.1 (tr x a.2)).prod

theorem translate_apply (s : SYM T) (x : E4) (l : List (T.L × Test)) (v : T.U.smooth) :
    T.U.move x (word T l v) = translateWord T l x (T.U.move x v) := by
  induction l with
  | nil => simp [word,translateWord]
  | cons a l ih =>
    change T.U.move x (T.field a.1 a.2 (word T l v)) =
      T.field a.1 (tr x a.2) (translateWord T l x (T.U.move x v))
    rw [Move.move_field s,ih]

theorem shifted_apply (s : SYM T) (x : E4) (l : List (T.L × Test)) (v : T.U.smooth) :
    shifted T (word T l) x v = translateWord T l x v := by
  have e : T.U.move x (T.U.move (-x) v) = v := by
    apply Subtype.ext
    change T.U.trans x (T.U.trans (-x) (v : T.H)) = (v : T.H)
    rw [← T.U.trans_add,add_neg_cancel,Move.trans_zero]
  rw [shifted_eq,translate_apply s,e]

#print axioms SpacetimeMixing.translateWord
#print axioms SpacetimeMixing.translate_apply
#print axioms SpacetimeMixing.shifted_apply
end SpacetimeMixing
