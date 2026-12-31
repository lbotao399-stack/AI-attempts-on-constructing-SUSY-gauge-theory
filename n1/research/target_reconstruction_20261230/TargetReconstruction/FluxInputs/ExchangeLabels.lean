import TargetReconstruction.FluxInputs.Points
import TargetReconstruction.Root.AlgebraBracket

namespace TargetReconstruction.Flux.Exchange
open Paper Function
noncomputable section

variable {k : ℕ} {α : Type}

/-- Swapping the two neighbours moves an insertion to the next slot. -/
theorem swap_insert (i : Fin k) (a : α) (u : Fin k → α) :
    i.castSucc.insertNth (α := fun _ => α) a u ∘ Equiv.swap i.castSucc i.succ =
      i.succ.insertNth (α := fun _ => α) a u := by
  funext j
  rcases Fin.eq_self_or_eq_succAbove i.succ j with rfl | ⟨b, rfl⟩
  · simp
  have h : Equiv.swap i.castSucc i.succ (i.succ.succAbove b) = i.castSucc.succAbove b := by
    rcases lt_trichotomy b i with lt | rfl | gt
    · have h₁ : b.castSucc < i.castSucc := Fin.castSucc_lt_castSucc_iff.mpr lt
      have h₂ : i.castSucc < i.succ := Fin.lt_def.mpr (Nat.lt_succ_self _)
      rw [Fin.succAbove_succ_of_le _ _ lt.le, Fin.succAbove_castSucc_of_lt _ _ lt,
        Equiv.swap_apply_of_ne_of_ne h₁.ne (h₁.trans h₂).ne]
    · simp
    · have h₁ : i.succ < b.succ := Fin.succ_lt_succ_iff.mpr gt
      have h₂ : i.castSucc < i.succ := Fin.lt_def.mpr (Nat.lt_succ_self _)
      rw [Fin.succAbove_succ_of_lt _ _ gt, Fin.succAbove_castSucc_of_le _ _ gt.le,
        Equiv.swap_apply_of_ne_of_ne (h₂.trans h₁).ne' h₁.ne']
  rw [comp_apply, h, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

/-- The old label follows an insertion at the left slot. -/
theorem after_left (i : Fin k) (a : α) (u : Fin k → α) :
    i.castSucc.insertNth (α := fun _ => α) a u i.succ = u i := by
  simpa only [Fin.succAbove_castSucc_self] using
    Fin.insertNth_apply_succAbove (α := fun _ => α) i.castSucc a u i

/-- The old label precedes an insertion at the right slot. -/
theorem before_right (i : Fin k) (a : α) (u : Fin k → α) :
    i.succ.insertNth (α := fun _ => α) a u i.castSucc = u i := by
  simpa only [Fin.succAbove_succ_self] using
    Fin.insertNth_apply_succAbove (α := fun _ => α) i.succ a u i

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {i : Fin k} {J : V} {y : Fin (k+1) → Space}

/-- An even neighbour moves past the insertion by applying statistics in the reversed order. -/
theorem even (ax : Euclidean o G) (hy : Injective y) (J : V) (u : Fin k → V)
    (hu : o.par (u i) = u i) :
    G (k+1) y (i.castSucc.insertNth (α := fun _ => V) J u) =
      G (k+1) (y ∘ Equiv.swap i.castSucc i.succ) (i.succ.insertNth (α := fun _ => V) J u) := by
  let σ := Equiv.swap i.castSucc i.succ
  rw [← swap_insert]
  have e := ax.even (k+1) i.castSucc i.succ rfl
    (i.castSucc.insertNth (α := fun _ => V) J u ∘ σ) (y ∘ σ) (hy.comp σ.injective)
    (by simpa only [σ, comp_apply, Equiv.swap_apply_left, after_left] using hu)
  have ss : σ ∘ σ = id := by funext a; simp [σ]
  change G (k+1) ((y ∘ σ) ∘ σ) ((i.castSucc.insertNth (α := fun _ => V) J u ∘ σ) ∘ σ) = _ at e
  rwa [comp_assoc, comp_assoc, ss, comp_id, comp_id] at e

/-- An odd neighbour changes the sign when exchanged with the odd insertion. -/
theorem odd (ax : Euclidean o G) (hy : Injective y) (hJ : o.par J = -J) (u : Fin k → V)
    (hu : o.par (u i) = -u i) :
    G (k+1) (y ∘ Equiv.swap i.castSucc i.succ) (i.succ.insertNth (α := fun _ => V) J u) =
      -G (k+1) y (i.castSucc.insertNth (α := fun _ => V) J u) := by
  rw [← swap_insert]
  exact ax.odd (k+1) i.castSucc i.succ rfl _ y hy
    (by rw [Fin.insertNth_apply_same, hJ]) (by rw [after_left, hu])

/-- Adding the even and odd identities puts parity on the exchanged label. -/
theorem statistics (ax : Euclidean o G) (hy : Injective y) (hJ : o.par J = -J)
    (i : Fin k) (u : Fin k → V) :
    G (k+1) y (i.castSucc.insertNth (α := fun _ => V) J u) =
      G (k+1) (y ∘ Equiv.swap i.castSucc i.succ)
        (i.succ.insertNth (α := fun _ => V) J (update u i (o.par (u i)))) := by
  have a := even (i := i) ax hy J (update u i (u i + o.par (u i)))
    (by rw [update_self, map_add, Algebra.par_twice, add_comm])
  have b := odd (i := i) ax hy hJ (update u i (u i - o.par (u i)))
    (by rw [update_self, map_sub, Algebra.par_twice, neg_sub])
  have l : update (i.castSucc.insertNth (α := fun _ => V) J u) i.succ (u i) =
      i.castSucc.insertNth (α := fun _ => V) J u := by
    simpa only [after_left] using update_eq_self (f := i.castSucc.insertNth (α := fun _ => V) J u) i.succ
  have r : update (i.succ.insertNth (α := fun _ => V) J u) i.castSucc (u i) =
      i.succ.insertNth (α := fun _ => V) J u := by
    simpa only [before_right] using update_eq_self (f := i.succ.insertNth (α := fun _ => V) J u) i.castSucc
  simp only [Fin.insertNth_update, Fin.succAbove_castSucc_self, Fin.succAbove_succ_self,
    MultilinearMap.map_update_add, MultilinearMap.map_update_sub, l, r] at a b ⊢
  linear_combination (a + b) / 2

end
end TargetReconstruction.Flux.Exchange
