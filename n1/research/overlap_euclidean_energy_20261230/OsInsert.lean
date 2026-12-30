import OsInside
import OsGraph
import OsDomain
import OsRawPair
import OsExtendPair

/-!
# A closable insertion with explicit adjoint on the invariant dense domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} {R : Alphabet L} {M : Motion R} {h : List L → ℂ} {E : Word R} {t : ℝ≥0}

theorem is_insert (M : Motion R) (b : Stable R) (S : Space (Word R)) (J : Word R)
    (t : ℝ≥0) :
    letI := S.normed
    letI := S.inner
    ∀ O : Module.End ℂ (LinearMap.range S.read),
      (∀ u, O (S.read.rangeRestrict u) = S.read.rangeRestrict (push (prepend M b J t) u)) →
      Inserts M S J t O := by
  letI := S.normed
  letI := S.inner
  intro O o w
  refine ⟨prepend M b J t w,rfl,?_⟩
  rw [o,push_atom]

theorem insertion (M : Motion R) (b : Stable R)
    (inv : ∀ x w, h (translate M x w) = h w)
    (S : Space (Word R)) (a : Realizes (kernel R h) S) (e : Inside E t) :
    ∃ O, Insertion M S E t O := by
  letI := S.normed
  letI := S.inner
  let J : Word R := ⟨_,mirror_right M b e⟩
  have k := extend_pair a.1 (prepend M b E t) (prepend M b J t) (internal R E.val)
    (internal_norm _ _) (adjoint_pair M b inv E J t rfl)
  obtain ⟨O,B,l,r,d⟩ := descend_pair S.dense _ _ _ (internal_norm _ _) k
  refine ⟨O,is_insert M b S E t O l,closing S O B _ d,?_,J,B,rfl,is_insert M b S J t B r,d⟩
  rw [l,push_atom,prepend_empty]

#print axioms OsReflection.is_insert
#print axioms OsReflection.insertion
end OsReflection
