import TargetUniformOrder.Controls

/-! Finite simultaneous choices for the period-then-cutoff order of quantifiers. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

def both (p : ℕ → ℕ → Prop) : Prop := ∀ᶠ m in atTop, ∀ᶠ n in atTop, p m n

theorem both.and {p q : ℕ → ℕ → Prop} (h : both p) (g : both q) :
    both (fun m n => p m n ∧ q m n) := by
  unfold both at *
  filter_upwards [h,g] with m hm gm
  exact hm.and gm

theorem both.prefix (M : ℕ) {p : ℕ → ℕ → ℕ → Prop} (hp : ∀ i, both (p i)) :
    both (fun m n => ∀ i ≤ M, p i m n) := by
  induction M with
  | zero =>
    simpa only [Nat.le_zero_eq,forall_eq] using hp 0
  | succ M ih =>
    unfold both at *
    filter_upwards [ih,hp (M+1)] with m hm he
    filter_upwards [hm,he] with n hn hg
    intro i hi
    rcases Nat.eq_or_lt_of_le hi with e|e
    · exact e.symm ▸ hg
    · exact hn i (Nat.le_of_lt_succ e)

theorem both.realized {p : ℕ → ℕ → Prop} (h : both p) : ∃ m n, p m n := by
  unfold both at h
  obtain ⟨m,hm⟩ := h.exists
  exact ⟨m,hm.exists⟩

end
end TargetReconstruction.UniformOrder
