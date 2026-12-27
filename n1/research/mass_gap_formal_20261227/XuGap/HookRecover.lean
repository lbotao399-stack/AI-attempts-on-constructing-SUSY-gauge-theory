import XuGap.HookReal

/-!
# Recovery modulo an arbitrary space of error families

Both chiralities must be controlled, including for a vacuum estimate.
This prevents using an adjoint norm identity on a single vacuum column.
-/
noncomputable section
namespace XuGap
variable {X : Type*} [AddCommGroup X] [Module ℂ X]

theorem hook_split {x y : X} (p : x - Complex.I • y = 0)
    (m : x - (-Complex.I) • y = 0) : x = 0 ∧ y = 0 := by
  rw [neg_smul] at m
  have hx : x = 0 := by
    linear_combination (norm := module) (1/2:ℂ) • p + (1/2:ℂ) • m
  exact ⟨hx,(smul_eq_zero.mp ((sub_eq_zero.mp p).symm.trans hx)).resolve_left
    Complex.I_ne_zero⟩

theorem hook_flip {x y : X} (p : Complex.I • x + y = 0)
    (m : (-Complex.I) • x + y = 0) : x = 0 ∧ y = 0 := by
  have h := hook_split (x := y) (y := x) (by rw [neg_smul] at m; rw [← m,sub_eq_add_neg,add_comm])
    (by rw [neg_smul,sub_neg_eq_add,add_comm,p])
  exact h.symm

variable (A : HookSix X)

theorem HookSix.separate (p : A.chiral Complex.I = HookPanel.zero)
    (m : A.chiral (-Complex.I) = HookPanel.zero) : A = HookSix.zero := by
  simp only [chiral,HookPanel.zero,HookPanel.mk.injEq] at p m
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12⟩ := p
  obtain ⟨m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11,m12⟩ := m
  obtain ⟨a1,b1⟩ := hook_split p1 m1
  obtain ⟨a2,b2⟩ := hook_split p2 m2
  obtain ⟨a3,b3⟩ := hook_flip p3 m3
  obtain ⟨a4,b4⟩ := hook_split p4 m4
  obtain ⟨a5,b5⟩ := hook_flip p5 m5
  obtain ⟨a6,b6⟩ := hook_flip p6 m6
  obtain ⟨a7,b7⟩ := hook_split (x := A.e.y2) (y := A.b.y2)
    (by rw [← neg_eq_zero,neg_sub,sub_eq_neg_add,p7])
    (by rw [← neg_eq_zero,neg_sub,sub_eq_neg_add,m7])
  obtain ⟨a8,b8⟩ := hook_flip p8 m8
  obtain ⟨a9,b9⟩ := hook_split p9 m9
  obtain ⟨a10,b10⟩ := hook_split p10 m10
  obtain ⟨a11,b11⟩ := hook_flip p11 m11
  obtain ⟨a12,b12⟩ := hook_split p12 m12
  rw [show A = HookSix.mk
    ⟨A.e.t1,A.e.x1,A.e.y1,A.e.z1,A.e.t2,A.e.x2,A.e.y2,A.e.z2,A.e.t3,A.e.x3,A.e.y3,A.e.z3⟩
    ⟨A.b.t1,A.b.x1,A.b.y1,A.b.z1,A.b.t2,A.b.x2,A.b.y2,A.b.z2,A.b.t3,A.b.x3,A.b.y3,A.b.z3⟩
    from rfl]
  rw [a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12]
  rfl

def HookSix.samples (W : Submodule ℂ X) (ζ : ℂ) : Prop :=
  ∀ a b, hookProbe a b → (A.chiral ζ).left a b ∈ W ∧ (A.chiral ζ).right a b ∈ W

theorem HookSix.recover (W : Submodule ℂ X)
    (p : A.samples W Complex.I) (m : A.samples W (-Complex.I)) (i j k : Fin 4) :
    A.project.tensor i j k ∈ W := by
  have h (ζ : ℂ) (he : A.samples W ζ) :
      (A.project.map W.mkQ).chiral ζ = HookPanel.zero := by
    rw [HookSix.chiral_map,HookSix.chiral_project]
    exact (A.chiral ζ).modulo W he
  have hz := HookSix.separate _ (h _ p) (h _ m)
  rw [← Submodule.Quotient.mk_eq_zero,← Submodule.mkQ_apply,← HookSix.tensor_map,hz]
  fin_cases i <;> fin_cases j <;> simp [tensor,zero,HookPanel.zero,HookPanel.row1,
    HookPanel.row2,HookPanel.row3] <;> fin_cases k <;> rfl

#print axioms XuGap.hook_split
#print axioms XuGap.hook_flip
#print axioms XuGap.HookSix.separate
#print axioms XuGap.HookSix.recover
end XuGap
