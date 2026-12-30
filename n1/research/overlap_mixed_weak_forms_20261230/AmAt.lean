import AmClaim
import IrAdj

/-!
# Translation stability without the vacuum line hypothesis
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

open GoT.Deriv

theorem transport_word (s : Seed T) (x : E4) (l : List (T.L × Test)) (v : T.U.smooth) :
    T.U.move x (word T l v) = translateWord T l x (T.U.move x v) := by
  induction l with
  | nil => simp [word,translateWord]
  | cons a l ih =>
    change T.U.move x (T.field a.1 a.2 (word T l v)) =
      T.field a.1 (tr x a.2) (translateWord T l x (T.U.move x v))
    have z : T.U.move x (T.field a.1 a.2 (word T l v)) =
        T.field a.1 (tr x a.2) (T.U.move x (word T l v)) :=
      Subtype.ext (s.field_trans _ _ _ _ (fun y => by simp [tr]) _)
    rw [z,ih]

theorem transport_shift (s : Seed T) (x : E4) (l : List (T.L × Test)) (v : T.U.smooth) :
    shifted T (word T l) x v = translateWord T l x v := by
  have e : T.U.move x (T.U.move (-x) v) = v := by
    apply Subtype.ext
    change T.U.trans x (T.U.trans (-x) (v : T.H)) = (v : T.H)
    rw [← T.U.trans_add,add_neg_cancel,Move.trans_zero]
  rw [shifted_eq,transport_word s,e]


theorem at_local (s : Seed T) (x : E4) {A : Module.End ℂ T.U.smooth} (p : A ∈ localPoly T) :
    atPoint T x A ∈ localPoly T := by
  unfold localPoly at p
  induction p using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l,c,rfl⟩ := ha
    have e : atPoint T x (word T l) = translateWord T l x :=
      LinearMap.ext (transport_shift s x l)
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

theorem at_fixed {u : T.U.smooth} (g : Fixed T u) (x : E4)
    (A : Module.End ℂ T.U.smooth) : (atPoint T x A u : T.H) = T.U.trans x (A u : T.H) := by
  change (T.U.move x (A (T.U.move (-x) u)) : T.H) = _
  rw [show T.U.move (-x) u = u from Subtype.ext (g _)]
  rfl

#print axioms MixedVacuum.transport_word
#print axioms MixedVacuum.transport_shift
#print axioms MixedVacuum.at_local
#print axioms MixedVacuum.at_fixed
end MixedVacuum
