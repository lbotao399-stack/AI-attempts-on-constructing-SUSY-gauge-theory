import Mathlib

/-!
# The point primitive in all dotted frames

Project the primitive of the scalar relation in one reference
frame, then rotate. The Casimir on the remaining point fields
is indexed by spin 3/2, 5/2, ... . The fundamental component
transforms by one common linear map of the dotted spinor.
-/

noncomputable section

namespace XuGap

/-- Representation data for the point fields. The projection takes
the odd, left scalar, dotted weight 1/2 component. The target
projection takes even left scalars of dotted weight zero. -/
structure DottedSpin (V Z : Type*) [AddCommGroup V] [Module ℂ V]
    [AddCommGroup Z] [Module ℂ Z] where
  q : Module.End ℂ V
  source : Module.End ℂ V
  target : Module.End ℂ V
  proj : ∀ v, q (source v) = target (q v)
  casimir : Module.End ℂ V
  first : Module.End ℂ V
  fundamental : V →ₗ[ℂ] Z →ₗ[ℂ] V
  component : ℕ → Module.End ℂ V
  finite : ∀ v, ∃ s : Finset ℕ, source v = first v + ∑ k ∈ s, component k v
  small : ∀ v, casimir (first v) = (3/4:ℂ) • first v
  large : ∀ k v, casimir (component k v) =
    (((k:ℂ)+3/2)*((k:ℂ)+5/2)) • component k v

variable {V Z : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Z] [Module ℂ Z]
  (D : DottedSpin V Z)

structure DottedFrame (z : Z) (q : Module.End ℂ V) where
  act : Module.End ℂ V
  rotate : ∀ v, q (act v) = act (D.q v)
  commute : ∀ v, D.casimir (act v) = act (D.casimir v)
  column : ∀ v, act (D.first v) = D.fundamental v z

variable {D} {z : Z} {q : Module.End ℂ V} (g : DottedFrame D z q)

def DottedFrame.Y (v : V) : V := g.act (D.source v)

def DottedFrame.higher (v : V) : V := g.Y v - D.fundamental v z

theorem DottedFrame.project_root (v x : V) (h : x = D.q v)
    (ht : D.target x = x) (hg : g.act x = x) : x = q (g.Y v) := by
  rw [DottedFrame.Y, g.rotate, D.proj, ← h, ht, hg]

theorem DottedFrame.split (v : V) :
    g.Y v = D.fundamental v z + g.higher v := by
  rw [DottedFrame.higher, add_sub_cancel]

end XuGap
