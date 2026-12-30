import MixProd
import MixTranslate
import OddFaces

/-!
# Translate the algebra without assuming any regularity of the commutant
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LocalCommutant
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

open SpacetimeMixing GoT.Deriv

def translation (T : Theory) (x : E4) : Module.End ℂ T.U.smooth where
  toFun := T.U.move x
  map_add' := Move.move_add x
  map_smul' := Move.move_smul x

def atPoint (T : Theory) (x : E4) (A : Module.End ℂ T.U.smooth) :
    Module.End ℂ T.U.smooth := translation T x * A * translation T (-x)

theorem preserved (s : SYM T) (x : E4) {A : Module.End ℂ T.U.smooth} (p : A ∈ localPoly T) :
    atPoint T x A ∈ localPoly T := by
  unfold localPoly at p
  induction p using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l,c,rfl⟩ := ha
    have e : atPoint T x (word T l) = translateWord T l x :=
      LinearMap.ext (shifted_apply s x l)
    rw [e]
    clear e
    induction l with
    | nil => exact unit_poly T
    | cons a l ih =>
      exact mul_poly (field_poly T _ _ (OddLocal.compact_tr a.2 (c a (List.mem_cons_self ..)) x))
        (ih (fun p hp => c p (List.mem_cons_of_mem _ hp)))
  | zero => simp [atPoint]
  | add a b _ _ i j =>
    rw [atPoint,mul_add,add_mul]
    exact (localPoly T).add_mem i j
  | smul c a _ i =>
    rw [atPoint,mul_smul_comm,smul_mul_assoc]
    exact (localPoly T).smul_mem _ i

theorem on_vacuum (s : SYM T) (x : E4) (A : Module.End ℂ T.U.smooth) :
    (atPoint T x A T.Ω : T.H) = T.U.trans x (A T.Ω : T.H) := by
  change (T.U.move x (A (T.U.move (-x) T.Ω)) : T.H) = _
  rw [Move.move_vac s]
  rfl

#print axioms LocalCommutant.translation
#print axioms LocalCommutant.atPoint
#print axioms LocalCommutant.preserved
#print axioms LocalCommutant.on_vacuum
end LocalCommutant
