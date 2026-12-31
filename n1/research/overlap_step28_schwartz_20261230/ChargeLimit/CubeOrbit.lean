import ChargeLimit.CubeCentral

/-! Only two orbits remain. The output direction either occurs in
the ordered curvature pair or is outside it. The two orders of the
pair give the same scalar. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}

lemma swap_ne {a b x : Fin 4} (h : x ≠ a) : Equiv.swap a b x ≠ b := by
  simpa only [Equiv.swap_apply_left] using (Equiv.swap a b).injective.ne h

lemma Current.hit (h : Current c A) (hrs : r ≠ s) :
    value c A r r s = value c A 0 0 1 := by
  rw [← h.permute r 0,Equiv.swap_apply_left]
  rw [← h.permute (Equiv.swap r 0 s) 1,Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne (swap_ne hrs.symm).symm (by decide : (0:Fin 4) ≠ 1)]

lemma Current.miss₀ (h : Current c A) (hr : μ ≠ 0) (hs : μ ≠ 1) :
    value c A μ 0 1 = value c A 2 0 1 := by
  rw [← h.permute μ 2,Equiv.swap_apply_left,
    Equiv.swap_apply_of_ne_of_ne hr.symm (by decide : (0:Fin 4) ≠ 2),
    Equiv.swap_apply_of_ne_of_ne hs.symm (by decide : (1:Fin 4) ≠ 2)]

lemma Current.miss₁ (h : Current c A) (hs : s ≠ 0) (hr : μ ≠ 0) (hne : μ ≠ s) :
    value c A μ 0 s = value c A 2 0 1 := by
  have hz : Equiv.swap s 1 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne hs.symm (by decide)
  rw [← h.permute s 1,hz,Equiv.swap_apply_left]
  exact h.miss₀ (by simpa only [hz] using (Equiv.swap s 1).injective.ne hr) (swap_ne hne)

lemma Current.miss (h : Current c A) (hrs : r ≠ s) (hr : μ ≠ r) (hs : μ ≠ s) :
    value c A μ r s = value c A 2 0 1 := by
  rw [← h.permute r 0,Equiv.swap_apply_left]
  exact h.miss₁ (swap_ne hrs.symm) (swap_ne hr) ((Equiv.swap r 0).injective.ne hs)

def inside (c : Bool) (A : Kernel) := value c A 0 0 1
def outside (c : Bool) (A : Kernel) := value c A 2 0 1

theorem Current.cases (h : Current c A) (hrs : r ≠ s) (μ : Fin 4) :
    value c A μ r s = if μ = r ∨ μ = s then inside c A else outside c A := by
  split
  · next ht =>
      rcases ht with rfl|rfl
      · exact h.hit hrs
      rw [h.value_swap]
      exact h.hit hrs.symm
  next ht => exact h.miss hrs (fun e => ht (.inl e)) (fun e => ht (.inr e))

end ChargeLimit.Cube
