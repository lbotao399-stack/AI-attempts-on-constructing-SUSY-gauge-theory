import OddFar

/-!
# Spacelike separation persists for opposite cone translations
-/
noncomputable section
open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace
open Complex Matrix
open GoT GoT.Theory LocalStress
namespace OddLocal
variable {T : Theory}

open GoT.Deriv Set

def Faces (u : E4) (f g : Test) : Prop :=
  ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, Cone u (x-y)

theorem swap_faces {u : E4} {f g : Test} (h : Faces u f g) : Faces (-u) g f := by
  intro y hy x hx
  rw [← neg_sub x y]
  exact cone_flip (h x hx y hy)

theorem faces_space {u : E4} {f g : Test} (h : Faces u f g) : Spacelike f g :=
  fun x hx y hy => cone_space (h x hx y hy)

theorem translate_support (f : Test) (x z : E4) (h : x ∈ tsupport (tr z f)) :
    x-z ∈ tsupport f := by
  have a : Function.support (⇑(tr z f)) ⊆ (fun y : E4 => y-z) ⁻¹' tsupport f := by
    intro y hy
    apply subset_tsupport
    simpa using hy
  exact closure_minimal a ((isClosed_tsupport f).preimage (continuous_id.sub continuous_const)) h

theorem compact_tr (f : Test) (c : HasCompactSupport f) (z : E4) :
    HasCompactSupport (tr z f) := by
  have e : tsupport (tr z f) ⊆ (fun x => x+z) '' tsupport f :=
    fun x hx => ⟨x-z,translate_support f x z hx,sub_add_cancel _ _⟩
  exact (IsCompact.image c (continuous_id.add continuous_const)).of_isClosed_subset
    (isClosed_tsupport _) e

theorem faces_left {u z : E4} {f g : Test} (h : Faces u f g) (k : Cone u z)
    {r : ℝ} (p : 0 ≤ r) : Faces u (tr (r • z) f) g := by
  intro x hx y hy
  have a := cone_ray (h _ (translate_support f x _ hx) y hy) k p
  rwa [show x-r • z-y+r • z = x-y by abel] at a

theorem faces_right {u z : E4} {f g : Test} (h : Faces u f g) (k : Cone (-u) z)
    {r : ℝ} (p : 0 ≤ r) : Faces u f (tr (r • z) g) := by
  have a := swap_faces (faces_left (swap_faces h) k p)
  rwa [neg_neg] at a

#print axioms OddLocal.Faces
#print axioms OddLocal.swap_faces
#print axioms OddLocal.faces_space
#print axioms OddLocal.translate_support
#print axioms OddLocal.compact_tr
#print axioms OddLocal.faces_left
#print axioms OddLocal.faces_right
end OddLocal
