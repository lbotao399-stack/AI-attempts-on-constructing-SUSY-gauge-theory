import XuGap.HookPanel

/-!
# An explicit inverse on the two cubic rows

Evaluate (a,b) at (1,0), (0,1), (1,1), (1,−1) in this order for
the left row, then the right row. No rank or spanning assumption.
-/
noncomputable section
namespace XuGap
variable {X : Type*} [AddCommGroup X] [Module ℂ X]

def hookInverse (h0 h1 h2 h3 h4 h5 h6 h7 : X) : HookPanel X :=
  ⟨(1/3:ℂ) • h0 - (1/24:ℂ) • h2 - (1/24:ℂ) • h3 - (1/3:ℂ) • h5 + (1/24:ℂ) • h6 - (1/24:ℂ) • h7,
   (-1/3:ℂ) • h1 + (1/24:ℂ) • h2 - (1/24:ℂ) • h3 + (1/3:ℂ) • h4 - (1/24:ℂ) • h6 - (1/24:ℂ) • h7,
   (1/3:ℂ) • h1 - (1/24:ℂ) • h2 + (1/24:ℂ) • h3 + (1/3:ℂ) • h4 - (1/24:ℂ) • h6 - (1/24:ℂ) • h7,
   (1/3:ℂ) • h0 - (1/24:ℂ) • h2 - (1/24:ℂ) • h3 + (1/3:ℂ) • h5 - (1/24:ℂ) • h6 + (1/24:ℂ) • h7,
   (1/6:ℂ) • h0 + (1/24:ℂ) • h2 + (1/24:ℂ) • h3 + (1/6:ℂ) • h5 + (1/24:ℂ) • h6 - (1/24:ℂ) • h7,
   (1/6:ℂ) • h1 + (1/24:ℂ) • h2 - (1/24:ℂ) • h3 + (1/6:ℂ) • h4 + (1/24:ℂ) • h6 + (1/24:ℂ) • h7,
   (-1/6:ℂ) • h1 - (1/24:ℂ) • h2 + (1/24:ℂ) • h3 + (1/6:ℂ) • h4 + (1/24:ℂ) • h6 + (1/24:ℂ) • h7,
   (1/6:ℂ) • h0 + (1/24:ℂ) • h2 + (1/24:ℂ) • h3 - (1/6:ℂ) • h5 - (1/24:ℂ) • h6 + (1/24:ℂ) • h7,
   (1/6:ℂ) • h1 - (1/12:ℂ) • h2 + (1/12:ℂ) • h3 + (1/6:ℂ) • h4 - (1/12:ℂ) • h6 - (1/12:ℂ) • h7,
   (1/6:ℂ) • h0 - (1/12:ℂ) • h2 - (1/12:ℂ) • h3 + (1/6:ℂ) • h5 - (1/12:ℂ) • h6 + (1/12:ℂ) • h7,
   (-1/6:ℂ) • h0 + (1/12:ℂ) • h2 + (1/12:ℂ) • h3 + (1/6:ℂ) • h5 - (1/12:ℂ) • h6 + (1/12:ℂ) • h7,
   (1/6:ℂ) • h1 - (1/12:ℂ) • h2 + (1/12:ℂ) • h3 - (1/6:ℂ) • h4 + (1/12:ℂ) • h6 + (1/12:ℂ) • h7⟩

variable (H : HookPanel X)

set_option maxHeartbeats 6000000 in
theorem HookPanel.rebuild :
    hookInverse (H.left 1 0) (H.left 0 1) (H.left 1 1) (H.left 1 (-1))
      (H.right 1 0) (H.right 0 1) (H.right 1 1) (H.right 1 (-1)) = H.cut := by
  simp only [hookInverse,cut,left,right,sample,one_pow,zero_pow (by decide : 2 ≠ 0),
    neg_sq,zero_mul,mul_zero,mul_one,one_mul,one_smul,zero_smul,sub_self,
    zero_add,add_zero,zero_sub,sub_zero,neg_zero,neg_neg,neg_smul]
  congr 1 <;> module

def hookProbe (a b : ℂ) : Prop :=
  (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨
  (a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = -1)

theorem HookPanel.vanish (h : ∀ a b, hookProbe a b → H.left a b = 0 ∧ H.right a b = 0) :
    H.cut = HookPanel.zero := by
  rw [← H.rebuild]
  obtain ⟨a,b⟩ := h 1 0 (by simp [hookProbe])
  obtain ⟨c,d⟩ := h 0 1 (by simp [hookProbe])
  obtain ⟨e,f⟩ := h 1 1 (by simp [hookProbe])
  obtain ⟨g,k⟩ := h 1 (-1) (by simp [hookProbe])
  simp [hookInverse,zero,a,b,c,d,e,f,g,k]

theorem HookPanel.modulo (W : Submodule ℂ X)
    (h : ∀ a b, hookProbe a b → H.left a b ∈ W ∧ H.right a b ∈ W) :
    H.cut.map W.mkQ = HookPanel.zero := by
  rw [← (H.natural W.mkQ).1]
  apply HookPanel.vanish
  intro a b hp
  rw [((H.natural W.mkQ).2 a b).1,((H.natural W.mkQ).2 a b).2]
  exact ⟨(Submodule.Quotient.mk_eq_zero _).2 (h a b hp).1,
    (Submodule.Quotient.mk_eq_zero _).2 (h a b hp).2⟩

#print axioms XuGap.HookPanel.rebuild
#print axioms XuGap.HookPanel.vanish
#print axioms XuGap.HookPanel.modulo
end XuGap
