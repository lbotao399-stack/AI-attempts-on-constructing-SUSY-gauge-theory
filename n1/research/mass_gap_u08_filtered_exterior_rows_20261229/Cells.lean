import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Arbitrary cell assignment on each draw. The input to the
multiplier is a whole coefficient at the selected endpoints. -/

namespace ExteriorRead
variable {κ τ E F : Type} [Fintype κ] [Fintype τ] [DecidableEq τ]
  [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℂ F]

noncomputable def group (g : κ → τ) (X : κ → E) (a : τ) :=
  ∑ i ∈ Finset.univ.filter (fun i => g i = a), X i

theorem group_price (g : κ → τ) (X : κ → E) :
    ∑ a, ‖group g X a‖ ≤ ∑ i, ‖X i‖ := by
  unfold group
  apply (Finset.sum_le_sum fun a _ => norm_sum_le _ X).trans
  exact le_of_eq (Finset.sum_fiberwise Finset.univ g (fun i => ‖X i‖))

theorem masked_cells (g : κ → τ) (X : κ → E) (w : κ → ℂ) (P : κ → E → F)
    (hw : ∀ i, ‖w i‖ ≤ 1) (hp : ∀ i x, ‖P i x‖ ≤ ‖x‖) :
    ∑ a, ‖group g (fun i => w i • P i (X i)) a‖ ≤ ∑ i, ‖X i‖ := by
  apply (group_price _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hw i)).trans (hp i _)

theorem telescope_cells (g : κ → τ) (X Y : κ → E) :
    |(∑ a, ‖group g X a‖) - ∑ a, ‖group g Y a‖| ≤ ∑ i, ‖X i - Y i‖ := by
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (group_price g (fun i => X i-Y i))
  refine Finset.sum_le_sum fun a _ => ?_
  simp only [group, Finset.sum_sub_distrib]
  exact abs_norm_sub_norm_le _ _

end ExteriorRead

#print axioms ExteriorRead.group
#print axioms ExteriorRead.group_price
#print axioms ExteriorRead.masked_cells
#print axioms ExteriorRead.telescope_cells
