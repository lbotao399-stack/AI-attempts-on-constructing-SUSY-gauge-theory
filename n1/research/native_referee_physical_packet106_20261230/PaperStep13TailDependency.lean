import PaperStep13TraceCore

/-! The actual prepared discrepancy depends only on finer trial
coordinates because the whole deterministic array history does.
No assumption of a fitted independent correction function. -/
namespace Paper.Step13TraceCore

theorem arrays_tail {k:ℕ} (R:PreparedReturn k) (b b':Trial k) :
    ∀ s:Fin (k+1), (∀ t:Fin (k+1),s≤t→b t=b' t) →
      arrays R b s=arrays R b' s := by
  intro s
  induction s using Fin.reverseInduction with
  | last =>
    intro h
    rw [arrays_last,arrays_last,h (Fin.last k) le_rfl]
  | cast j ih =>
    intro h
    have hle : j.castSucc≤j.succ:=Fin.le_iff_val_le_val.mpr (by simp)
    have he := h j.succ hle
    have ha := ih (fun t ht=>h t (hle.trans ht))
    rw [arrays_step,arrays_step,he,ha]

theorem actual_discrepancy_tail {k:ℕ} (R:PreparedReturn k) (m:ℕ→ℂ)
    (b b':Trial k) (j:Fin k)
    (h : ∀ t:Fin (k+1),j.succ≤t→b t=b' t) :
    discrepancy R m b j.val=discrepancy R m b' j.val := by
  simp only [discrepancy,dif_pos j.isLt]
  change b j.succ+m j.val-(R.step j (b j.succ) (arrays R b j.succ)).1=
    b' j.succ+m j.val-(R.step j (b' j.succ) (arrays R b' j.succ)).1
  rw [h j.succ le_rfl,arrays_tail R b b' j.succ h]

end Paper.Step13TraceCore
#print axioms Paper.Step13TraceCore.arrays_tail
#print axioms Paper.Step13TraceCore.actual_discrepancy_tail
