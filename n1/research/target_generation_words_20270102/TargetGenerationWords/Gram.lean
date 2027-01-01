import TargetGenerationWords.Involution

/-! Limit of matrices on finite families. On the future side the reflected word occurs on the right, by transposition of the past form. -/

namespace TargetGenerationWords
noncomputable section
open Filter Paper TargetReconstruction TargetReconstruction.Periodic.WordN
open TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
open scoped ComplexConjugate Topology SchwartzMap
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
   {S : ℕ → Word V → ℂ} {d : ℕ → ℝ} {W : Word V → ℂ}
theorem below_time {α : Type} {w : Word α} (b : Disjoined w) :
    ∀ᶠ C : ℝ in atTop, ∀ e ∈ w, ∀ x ∈ tsupport e.2, -C < x 3 := by
  have p : ∀ᶠ C : ℝ in atTop, ∀ j : Fin w.length, ∀ x ∈ tsupport (w.get j).2, -C < x 3 := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨B,hB⟩ := (b.1 _ (List.get_mem w j)).isCompact.isBounded.exists_norm_le
    filter_upwards [eventually_gt_atTop B] with C hC x hx
    have a := (PiLp.norm_apply_le x 3).trans_lt ((hB x hx).trans_lt hC)
    rw [Real.norm_eq_abs] at a
    exact (abs_lt.mp a).1
  filter_upwards [p] with C hC e he
  obtain ⟨j,rfl⟩ := List.get_of_mem he
  exact hC j

omit [AddCommGroup V] [Module ℂ V] in
theorem past_eventually (hd : Tendsto d atTop atTop) {w : Word V} (b : past w) :
    ∀ᶠ i in atTop, Separate (d i) w ∧ InHalf (d i) w := by
  obtain ⟨C,hC⟩ := (below_time b.1).exists
  filter_upwards [TargetLabelMotion.eventual_separation hd b.1,
    hd.eventually (eventually_gt_atTop (2*C))] with i hi ht
  exact ⟨hi,fun e he x hx => ⟨lt_trans (by linarith : -(d i / 2) < -C)
    (hC _ he x hx),b.2 _ he x hx⟩⟩

def realPositive (z : ℂ) : Prop := 0 ≤ z.re ∧ z.im = 0

theorem on_past (h : PeriodicLaws o d S) (l : Limits S W)
    {n : ℕ} {w : Fin n → Word V} (hw : ∀ i, past (w i)) (c : Fin n → ℂ) :
    realPositive (∑ i, ∑ j, conj (c i) * c j * W (rf o (w i) ++ w j)) := by
  let v := fun T : Word V → ℂ => ∑ i, ∑ j, conj (c i) * c j * T (rf o (w i) ++ w j)
  have lim : Tendsto (fun k => v (S k)) atTop (𝓝 (v W)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (l _ (join (to_future o (hw i)) (hw j))).const_mul _
  have a : ∀ᶠ k in atTop, realPositive (v (S k)) := by
    filter_upwards [eventually_all.mpr (fun i => past_eventually h.periods (hw i))] with k hk
    obtain ⟨r,hr,e⟩ := h.positive k n c w _ hk fun i => reflected_rf o (w i)
    unfold v
    rw [e]
    exact ⟨hr,rfl⟩
  exact ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp lim)
       (a.mono fun _ hi => hi.1),
    tendsto_nhds_unique_of_eventuallyEq (Complex.continuous_im.continuousAt.tendsto.comp lim)
      tendsto_const_nhds (a.mono fun _ hi => hi.2)⟩

theorem on_future (h : PeriodicLaws o d S) (l : Limits S W)
    {n : ℕ} {w : Fin n → Word V} (hw : ∀ i, future (w i)) (c : Fin n → ℂ) :
    realPositive (∑ i, ∑ j, conj (c i) * c j * W (w j ++ rf o (w i))) := by
  have p := on_past h l (w := fun i => rf o (w i)) (fun i => to_past o (hw i))
    (fun i => conj (c i))
  rw [Finset.sum_comm] at p
  simpa only [starRingEnd_self_apply,reflect_gram h l (hw _) (hw _),mul_comm] using p

end
end TargetGenerationWords

#print axioms TargetGenerationWords.below_time
#print axioms TargetGenerationWords.past_eventually
#print axioms TargetGenerationWords.realPositive
#print axioms TargetGenerationWords.on_past
#print axioms TargetGenerationWords.on_future
