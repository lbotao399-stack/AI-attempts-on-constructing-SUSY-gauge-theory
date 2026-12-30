import AmLocality
import AmTwist
import MixParity

/-!
# The central Lorentz element implements the label grading
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

theorem twist_field (a : Graded T) (V : T.L) (f : Test) :
    twist T (T.field V f) = T.field (T.par V) f := by
  have u : lo T (-1) * T.field V f = T.field (T.par V) f * lo T (-1) := by
    ext v
    exact a.rotate V f v
  rw [twist,u,mul_assoc,square,mul_one]

theorem twist_word (a : Graded T) (l : List (T.L × Test)) :
    twist T (word T l) = word T (mirror T l) := by
  induction l with
  | nil => simp [word,twist,mirror,square]
  | cons u l ih =>
    change twist T (T.field u.1 u.2 * word T l) =
      T.field (T.par u.1) u.2 * word T (mirror T l)
    rw [twist_mul,twist_field a,ih]

theorem twist_local (a : Graded T) {A : Module.End ℂ T.U.smooth} (p : A ∈ localPoly T) :
    twist T A ∈ localPoly T := by
  unfold localPoly at p
  induction p using Submodule.span_induction with
  | mem x h =>
    obtain ⟨l,c,rfl⟩ := h
    rw [twist_word a]
    exact Submodule.subset_span ⟨_,mirror_compact c,rfl⟩
  | zero => simp [twist]
  | add x y _ _ i j =>
    rw [twist,mul_add,add_mul]
    exact (localPoly T).add_mem i j
  | smul c x _ i =>
    rw [twist,mul_smul_comm,smul_mul_assoc]
    exact (localPoly T).smul_mem _ i

#print axioms MixedVacuum.twist_field
#print axioms MixedVacuum.twist_word
#print axioms MixedVacuum.twist_local
end MixedVacuum
