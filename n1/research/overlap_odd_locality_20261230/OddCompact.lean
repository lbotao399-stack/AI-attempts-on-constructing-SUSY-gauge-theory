import OddCover
import OddCancel

/-!
# From the cone identity to arbitrary compact spacelike pairs
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open CurrentBalance Set

theorem compact_pair (s : Seed T) (d : Data T) (v : T.U.smooth) (m : Small T v)
    (V W : T.L) (pV : T.par V = -V) (pW : T.par W = -W) (f g : Test)
    (cf : HasCompactSupport f) (cg : HasCompactSupport g) (h : Spacelike f g) :
    pair T V W f g v = 0 := by
  let P (f g : Test) := pair T V W f g v = 0
  have zero (a : Test) : P a 0 := by simp [P,pair]
  have plus (a b c : Test) (u : P a b) (w : P a c) : P a (b+c) := by
    change right T V W a (b+c) v = 0
    rw [map_add, LinearMap.add_apply, show right T V W a b v = 0 from u,
      show right T V W a c v = 0 from w, add_zero]
  have plus' (a b : Test) (u : P a g) (w : P b g) : P (a+b) g := by
    unfold P at *
    rw [exchange] at u w ⊢
    change right T W V g (a+b) v = 0
    rw [map_add, LinearMap.add_apply, show right T W V g a v = 0 from u,
      show right T W V g b v = 0 from w, add_zero]
  have base : ∀ i j : Test, HasCompactSupport i → HasCompactSupport j →
      ∀ u, Direction u → Faces u i j → P i j :=
    fun i j ci cj _ du k => cancel s d v m V W pV pW i j ci cj du k
  suffices ∃ U : Set E4, IsOpen U ∧ tsupport f ⊆ U ∧
      ∀ i : Test, HasCompactSupport i → tsupport i ⊆ U → P i g by
    obtain ⟨U,_,i,k⟩ := this
    exact k f cf i
  refine glue (fun i => P i g) (by simp [P,pair]) plus' cf ?_
  intro x hx
  obtain ⟨U,O,a,_,e,j,k⟩ := right_cover P zero plus base cg x (h x hx)
  exact ⟨U,a,e,fun i ci hi => k i g ci cg hi j⟩

#print axioms OddLocal.compact_pair
end OddLocal
