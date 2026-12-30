import OsSlabClaim
import OsTranslate

/-!
# Finite compact supports fit into an open time slab
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} {R : Alphabet L} {M : Motion R} {h : List L → ℂ} {E : Word R} {t : ℝ≥0}

theorem upper (u : List L) (k : ∀ a ∈ u, IsCompact (R.foot a)) :
    ∃ t : ℝ, 0 < t ∧ ∀ a ∈ u, ∀ x ∈ R.foot a, x 0 < t := by
  induction u with
  | nil => exact ⟨1,zero_lt_one,by simp⟩
  | cons a u i =>
    obtain ⟨t,p,d⟩ := i (fun b h => k b (List.mem_cons_of_mem _ h))
    have f : Continuous (fun x : E4 => x 0) := by fun_prop
    obtain ⟨C,c⟩ := ((k a (List.mem_cons_self)).image f).bddAbove
    refine ⟨max t (C+1),lt_of_lt_of_le p (le_max_left _ _),?_⟩
    intro b j x y
    rcases List.mem_cons.mp j with rfl|z
    · have m : x 0 ≤ C := c ⟨x,y,rfl⟩
      exact lt_of_lt_of_le (by linarith : x 0 < C+1) (le_max_right _ _)
    · exact lt_of_lt_of_le (d b z x y) (le_max_left _ _)

theorem inside (E : Word R) : ∃ t : ℝ≥0, Inside E t := by
  obtain ⟨t,p,d⟩ := upper E.val (R := R) (fun a k => (E.property.2 _ k).1)
  exact ⟨⟨t,p.le⟩,p,d⟩

theorem mirror_right (M : Motion R) (b : Stable R) (e : Inside E t) :
    Right R (reflected R (translate M (time (-(t:ℝ))) E.val)) := by
  refine ⟨b.mirror _ (M.admits _ _ E.property.1),?_⟩
  intro c j
  obtain ⟨a,k,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp j)
  obtain ⟨w,g,rfl⟩ := List.mem_map.mp k
  obtain ⟨d,_⟩ := E.property.2 w g
  constructor
  · apply b.compact
    rw [M.foot]
    exact d.image (continuous_const.add continuous_id)
  · intro y hy
    obtain ⟨x,jx,r⟩ := b.normal _ _ hy
    rw [M.foot] at jx
    obtain ⟨z,hz,rfl⟩ := jx
    have n := e.2 w g z hz
    simp only [r,PiLp.add_apply,time,EuclideanSpace.single_apply,if_true]
    linarith

#print axioms OsReflection.upper
#print axioms OsReflection.inside
#print axioms OsReflection.mirror_right
end OsReflection
