import OddPhysical

/-! # Compact time-ordered tests have a common radius and time separation

On the topological support, all reciprocal time gaps form a continuous
map into a finite product of real lines. Its norm is bounded even when
the index set of ordered pairs is empty.
-/
namespace Paper.Occupied
open scoped SchwartzMap
noncomputable section
variable {j : ℕ}

def orderedWindow (r : ℕ) (y : Fin j → Space) : Prop :=
  ‖y‖ ≤ (r:ℝ)+1 ∧ ∀ i k, i < k → ((r:ℝ)+1)⁻¹ ≤ y i 3 - y k 3

theorem orderedWindow_time {r : ℕ} {y : Fin j → Space} (h : orderedWindow r y) :
    StrictAnti (fun i => y i 3) := by
  intro i k hik
  have hp : 0 < ((r:ℝ)+1)⁻¹ := by positivity
  exact sub_pos.mp (hp.trans_le (h.2 i k hik))

theorem orderedWindow_tsupport (f : 𝓢(Fin j → Space,ℂ)) (hf : TimeOrdered f) :
    ∃ r, ∀ y ∈ tsupport f, orderedWindow r y := by
  classical
  let g (y : Fin j → Space) (p : {t : Fin j × Fin j // t.1 < t.2}) : ℝ :=
    (y p.val.1 3 - y p.val.2 3)⁻¹
  have hc : ContinuousOn g (tsupport f) := by
    refine continuousOn_pi.2 fun p => ?_
    have hd : Continuous (fun y : Fin j → Space => y p.val.1 3 - y p.val.2 3) := by
      fun_prop
    exact hd.continuousOn.inv₀ fun y hy =>
      (sub_pos.mpr (hf.2 hy p.val.1 p.val.2 p.property)).ne'
  obtain ⟨C,hC⟩ := hf.1.isCompact.exists_bound_of_continuousOn hc
  obtain ⟨B,hB⟩ := hf.1.isCompact.exists_bound_of_continuousOn
    (show Continuous (fun y : Fin j → Space => y) from continuous_id).continuousOn
  obtain ⟨r,hr⟩ := exists_nat_gt (max B C)
  have hm : max B C ≤ (r:ℝ)+1 := hr.le.trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨r,fun y hy => ⟨(hB y hy).trans ((le_max_left _ _).trans hm),?_⟩⟩
  intro i k hik
  have hp : 0 < y i 3 - y k 3 := sub_pos.mpr (hf.2 hy i k hik)
  refine (inv_le_comm₀ (by positivity : 0 < (r:ℝ)+1) hp).2 ?_
  have hgap : ‖(y i 3 - y k 3)⁻¹‖ ≤ C :=
    (norm_le_pi_norm (g y) ⟨(i,k),hik⟩).trans (hC y hy)
  rw [Real.norm_of_nonneg (inv_pos.mpr hp).le] at hgap
  exact hgap.trans ((le_max_right _ _).trans hm)

theorem orderedWindow_support (f : 𝓢(Fin j → Space,ℂ)) (hf : TimeOrdered f) :
    ∃ r, ∀ y, f y ≠ 0 → orderedWindow r y := by
  obtain ⟨r,hr⟩ := orderedWindow_tsupport f hf
  exact ⟨r,fun y hy => hr y (subset_tsupport _ hy)⟩

end
end Paper.Occupied
