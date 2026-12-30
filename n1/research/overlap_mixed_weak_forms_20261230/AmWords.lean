import AmClaim
import IrSingle
import MixProd

/-!
# Track a compact adjoint and the two local tests together
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

variable {B : T.H →L[ℂ] T.H}

theorem words (s : Seed T) (h : Single T B) (l : List (T.L × Test))
    (c : CompactWord (T := T) l) : ∃ D ∈ localPoly T, Paired (T := T) B (word T l) D := by
  induction l with
  | nil => exact ⟨1,unit_poly T,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  | cons a l ih =>
    have t : CompactWord (T := T) l := fun p hp => c p (List.mem_cons_of_mem _ hp)
    have k := c a (List.mem_cons_self ..)
    obtain ⟨D,d,j,u⟩ := ih t
    have e : IsAdj (T.field a.1 a.2) (T.field (T.star a.1) (cj a.2)) :=
      s.field_star _ _ _ (cj_apply _)
    refine ⟨_,mul_poly d (field_poly T _ _ (compact_star a.2 k)),e.mul j,?_⟩
    intro v p w q
    change ⟪(w : T.H),B (T.field a.1 a.2 (word T l v) : T.H)⟫_ℂ =
      ⟪(D (T.field (T.star a.1) (cj a.2) w) : T.H),B (v : T.H)⟫_ℂ
    rw [h _ a.2 (cj a.2) k (cj_apply _) _ (insert_word t p) _ q]
    exact u v p _ (insert_field _ (compact_star a.2 k) q)

#print axioms MixedVacuum.words
end MixedVacuum
