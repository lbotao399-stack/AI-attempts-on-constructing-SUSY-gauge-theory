import AmCrossField

/-!
# Pass an escaping polynomial through a fixed compact test algebra
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

variable {X Y A D : Module.End ℂ T.U.smooth}
variable {B C : T.H →L[ℂ] T.H}

theorem cross_word (s : Seed T) (a : Graded T) (p : X ∈ localPoly T)
    (o : Bool) (e : twist T X = if o then -X else X)
    {l : List (T.L × Test)} (q : CompactWord (T := T) l) :
    ∀ᶠ t : ℝ in atTop,
      atPoint T (ray t) X * word T l =
        (if o then twist T (word T l) else word T l) * atPoint T (ray t) X := by
  induction l with
  | nil =>
    rw [twist_word a]
    simp [word,mirror]
  | cons v l ih =>
    have u := ih (fun b hb => q b (List.mem_cons_of_mem _ hb))
    filter_upwards [u,cross_one s a p o e (q v (List.mem_cons_self ..)) v.1] with t h k
    rw [show word T (v :: l) = T.field v.1 v.2 * word T l from rfl,
      ← mul_assoc,k,mul_assoc,h,← mul_assoc,twist_mul]
    cases o <;> rfl

theorem cross (s : Seed T) (a : Graded T) (p : X ∈ localPoly T)
    (o : Bool) (e : twist T X = if o then -X else X) (q : A ∈ localPoly T) :
    ∀ᶠ t : ℝ in atTop,
      atPoint T (ray t) X * A =
        (if o then twist T A else A) * atPoint T (ray t) X := by
  unfold localPoly at q
  induction q using Submodule.span_induction with
  | mem y r =>
    obtain ⟨l,c,rfl⟩ := r
    exact cross_word s a p o e c
  | zero => simp [twist]
  | add x y _ _ i j =>
    filter_upwards [i,j] with t h k
    rw [mul_add,h,k]
    cases o <;> simp [twist,mul_add,add_mul]
  | smul c x _ i =>
    filter_upwards [i] with t h
    rw [mul_smul_comm,h]
    cases o <;> simp [twist,mul_smul_comm,smul_mul_assoc]

#print axioms MixedVacuum.cross_word
#print axioms MixedVacuum.cross
end MixedVacuum
