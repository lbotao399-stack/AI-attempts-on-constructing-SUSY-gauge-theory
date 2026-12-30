import IrFields
import IrInsert
import MixAdj

/-!
# From single compact-field tests to ordered products on the common local core
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
namespace LocalCommutant
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

open SpacetimeMixing
variable {B : T.H →L[ℂ] T.H}

def Paired (B : T.H →L[ℂ] T.H) (A D : Module.End ℂ T.U.smooth) : Prop :=
  IsAdj A D ∧ ∀ v ∈ T.localVectors, ∀ w ∈ T.localVectors,
    ⟪(w : T.H),B (A v : T.H)⟫_ℂ = ⟪(D w : T.H),B (v : T.H)⟫_ℂ

theorem paired_word (s : SYM T) (h : Single T B) (l : List (T.L × Test))
    (c : CompactWord (T := T) l) : ∃ D, Paired (T := T) B (word T l) D := by
  induction l with
  | nil => exact ⟨1,fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  | cons a l ih =>
    have t : CompactWord (T := T) l := fun p hp => c p (List.mem_cons_of_mem _ hp)
    have k := c a (List.mem_cons_self ..)
    obtain ⟨D,j,u⟩ := ih t
    refine ⟨_,(adj_field s a.1 a.2).mul j,?_⟩
    intro v p w q
    change ⟪(w : T.H),B (T.field a.1 a.2 (word T l v) : T.H)⟫_ℂ =
      ⟪(D (T.field (T.star a.1) (cj a.2) w) : T.H),B (v : T.H)⟫_ℂ
    rw [h _ a.2 (cj a.2) k (cj_apply _) _ (insert_word t p) _ q]
    exact u v p _ (insert_field _ (compact_star a.2 k) q)

#print axioms LocalCommutant.Paired
#print axioms LocalCommutant.paired_word
end LocalCommutant
