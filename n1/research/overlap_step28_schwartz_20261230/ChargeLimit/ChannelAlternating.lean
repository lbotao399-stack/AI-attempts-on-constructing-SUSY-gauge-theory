import ChargeLimit.ChannelVariation

/-! All invariant color trilinears alternate, including at repeated indices. -/
noncomputable section
open Paper Matrix Complex
namespace ChargeLimit.Channel.Color
variable {i j k a b c : C}

variable {F : Trio}

lemma Invariant₃.two (h : Invariant₃ F) (hab : a ≠ b) :
    F a a b = 0 ∧ F a b a = 0 ∧ F b a a = 0 := by
  obtain ⟨d,ha,hb⟩ := third a b
  refine ⟨?_,?_,?_⟩
  · simpa [ha,hb.symm,hab.symm] using h.plane_zero b d a a d
  · simpa [ha,hb.symm,hab.symm] using h.plane_zero b d a d a
  · simpa [ha,hb.symm,hab.symm] using h.plane_zero b d d a a

lemma Invariant₃.diag (h : Invariant₃ F) (a : C) : F a a a = 0 := by
  obtain ⟨d,ha,_⟩ := third a a
  simpa [ha,ha.symm,(h.two ha).1,(h.two ha).2.1] using h.plane_zero a d d a a

lemma Invariant₃.repeated (h : Invariant₃ F) (a b : C) :
    F a a b = 0 ∧ F a b a = 0 ∧ F b a a = 0 := by
  by_cases hab : a = b
  · subst b; exact ⟨h.diag _,h.diag _,h.diag _⟩
  exact h.two hab

theorem Invariant₃.swap₁ (h : Invariant₃ F) (a b c : C) : F a b c = -F b a c := by
  by_cases he : a = b
  · subst b; rw [(h.repeated a c).1,neg_zero]
  by_cases ha : a = c
  · subst c; rw [(h.repeated a b).2.1,(h.repeated a b).2.2,neg_zero]
  by_cases hb : b = c
  · subst c; rw [(h.repeated b a).2.2,(h.repeated b a).2.1,neg_zero]
  exact eq_neg_of_add_eq_zero_left (by simpa [he,ha,hb] using h.plane_zero a b b b c)

theorem Invariant₃.swap₂ (h : Invariant₃ F) (a b c : C) : F a b c = -F a c b := by
  by_cases he : b = c
  · subst c; rw [(h.repeated b a).2.2,neg_zero]
  by_cases ha : b = a
  · subst b; rw [(h.repeated a c).1,(h.repeated a c).2.1,neg_zero]
  by_cases hb : c = a
  · subst c; rw [(h.repeated a b).2.1,(h.repeated a b).1,neg_zero]
  exact eq_neg_of_add_eq_zero_left (by simpa [he,ha,hb] using h.plane_zero b c a c c)

end ChargeLimit.Channel.Color
