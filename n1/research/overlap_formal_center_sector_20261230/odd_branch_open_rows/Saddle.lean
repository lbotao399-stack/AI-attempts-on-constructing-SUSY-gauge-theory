import Rectangular

/-!
Linearization of the two fixed-space Grams on a rectangular row.
No spectral hypotheses enter the square identity. The analytic gap,
decay and path estimates are separate.
-/

namespace Rectangular
namespace Row
open Space
variable {F G U : Type} [Space F] [Space G] [Space U] (r : Row F G U)

/-- The third coordinate is the actual retained target. -/
def saddle (v : (F × G) × U) : (F × G) × U :=
  ((r.P (r.rf v.2) + (v.1.1 - r.P v.1.1),
    r.Q (r.rg v.2) + (v.1.2 - r.Q v.1.2)),
   r.act (r.P v.1.1) (r.Q v.1.2))

theorem proj_residual {X : Type} [Space X] (p : Lin X X)
    (hp : ∀ x, p (p x) = p x) (x a : X) :
    p (p a + (x - p x)) = p a := by
  rw [Lin.add,Lin.sub,hp,hp,sub_self,az]

theorem keep_residual {X : Type} [Space X] (p : Lin X X)
    (hp : ∀ x, p (p x) = p x) (x a : X) :
    p a + (x - p x) - p (p a + (x - p x)) = x - p x := by
  rw [proj_residual p hp,add_cancel]

/-- Both Grams including the identity on the unused domain. -/
theorem saddle_square (v : F × G) (u : U) :
    r.saddle (r.saddle (v,u)) = (r.completed v, r.Z u) := by
  simp only [saddle,completed,Z,keep_residual r.P r.projP,
    keep_residual r.Q r.projQ,proj_residual r.P r.projP,
    proj_residual r.Q r.projQ,add_cancel]

theorem saddle_active (x : F) (z : G) (hx : r.P x = x) (hz : r.Q z = z) :
    r.saddle ((x,z),0) = ((0,0), r.act x z) := by
  simp only [saddle,Lin.zero,hx,hz,sub_self,az]

theorem saddle_injective_restriction
    (hinj : ∀ v w, r.saddle v = r.saddle w → v = w)
    (x y : F) (z t : G) (hx : r.P x = x) (hy : r.P y = y)
    (hz : r.Q z = z) (ht : r.Q t = t) (h : r.act x z = r.act y t) :
    (x,z) = (y,t) := by
  have hw := hinj ((x,z),0) ((y,t),0) (by rw [r.saddle_active _ _ hx hz,
    r.saddle_active _ _ hy ht,h])
  exact congrArg Prod.fst hw

theorem saddle_surjective_restriction
    (hsurj : ∀ w, ∃ v, r.saddle v = w) (u : U) :
    ∃ x z, r.P x = x ∧ r.Q z = z ∧ r.act x z = u := by
  obtain ⟨v,hv⟩ := hsurj ((0,0),u)
  exact ⟨r.P v.1.1, r.Q v.1.2, r.projP _, r.projQ _, congrArg Prod.snd hv⟩

theorem saddle_completed_injective
    (hinj : ∀ v w, r.saddle v = r.saddle w → v = w)
    (v w : F × G) (h : r.completed v = r.completed w) : v = w := by
  have hw := hinj (v,0) (w,0) (hinj _ _ (by rw [saddle_square,saddle_square,h]))
  exact congrArg Prod.fst hw

theorem saddle_target_injective
    (hinj : ∀ v w, r.saddle v = r.saddle w → v = w)
    (u t : U) (h : r.Z u = r.Z t) : u = t := by
  have hw := hinj ((0,0),u) ((0,0),t) (hinj _ _ (by rw [saddle_square,saddle_square,h]))
  exact congrArg Prod.snd hw

theorem saddle_target_surjective
    (hsurj : ∀ w, ∃ v, r.saddle v = w) (u : U) :
    ∃ t, r.Z t = u := by
  obtain ⟨v,hv⟩ := hsurj ((0,0),u)
  obtain ⟨⟨w,t⟩,hw⟩ := hsurj v
  exact ⟨t,congrArg Prod.snd (show (r.completed w, r.Z t) = ((0,0),u) by
    rw [← r.saddle_square,hw,hv])⟩

end Row

namespace Gram
open Space
variable {F G U : Type} [Space F] [Space G] [Space U] {r : Row F G U} (g : Gram r)

def back (v : (F × G) × U) : (F × G) × U :=
  ((g.K v.2 + (v.1.1 - r.P v.1.1), g.T v.2 + (v.1.2 - r.Q v.1.2)),
    g.N (r.act (r.P v.1.1) (r.Q v.1.2)))

theorem inverse_column (u : U) :
    r.saddle ((g.K u,g.T u),0) = ((0,0),u) := by
  rw [r.saddle_active _ _ (g.K_in _) (g.T_in _),g.right_inverse]

theorem back_right (v : F × G) (u : U) :
    r.saddle (g.back (v,u)) = (v,u) := by
  have h := Prod.mk.inj (g.left_inverse (r.projP v.1) (r.projQ v.2))
  have hf := h.1
  have hg := h.2
  unfold K at hf
  unfold T at hg
  simp only [Row.saddle,back, K,T, Row.proj_residual r.P r.projP,
    Row.proj_residual r.Q r.projQ,add_cancel,hf,hg]
  rw [comm (r.P v.1),undo,comm (r.Q v.2),undo]
  exact Prod.ext rfl (g.right_inverse _)

theorem back_left (hN : ∀ u, g.N (r.Z u) = u) (v : F × G) (u : U) :
    g.back (r.saddle (v,u)) = (v,u) := by
  have h := Prod.mk.inj (g.left_inverse (r.projP v.1) (r.projQ v.2))
  simp only [Row.saddle,back,Row.proj_residual r.P r.projP,
    Row.proj_residual r.Q r.projQ,add_cancel,h.1,h.2]
  rw [comm (r.P v.1),undo,comm (r.Q v.2),undo]
  exact Prod.ext rfl (hN _)

end Gram
end Rectangular
