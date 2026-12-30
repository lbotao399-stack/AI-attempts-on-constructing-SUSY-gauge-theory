import PairedWords.Cone

/-! Characterizations by cofinal ultrafilters. These do not exchange quantifiers over labels and periods. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology


theorem recover_bound (x : ℕ → ℂ)
    (h : ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop → ∃ L, Tendsto x 𝒰 (𝓝 L)) :
    ∃ C : ℝ, ∀ᶠ N in atTop, ‖x N‖ ≤ C := by
  by_contra bad
  simp only [eventually_atTop] at bad
  push_neg at bad
  choose j hj using (fun n : ℕ => bad (n : ℝ) n)
  have hjt : Tendsto j atTop atTop := tendsto_atTop_mono (fun n => (hj n).1) tendsto_id
  let 𝒱 := Ultrafilter.of (atTop : Filter ℕ)
  have hc : (𝒱 : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨u,hu⟩ := h (Ultrafilter.map j 𝒱) (by
    rw [Ultrafilter.coe_map]
    exact hjt.mono_left hc)
  rw [Ultrafilter.coe_map,tendsto_map'_iff] at hu
  have h₁ := hu.norm.eventually (gt_mem_nhds (show ‖u‖ < ‖u‖ + 1 by linarith))
  have h₂ := (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (‖u‖ + 1))).filter_mono hc
  obtain ⟨n,h₃,h₄⟩ := (h₁.and h₂).exists
  exact (not_le_of_gt (hj n).2 (le_trans (show ‖x (j n)‖ < ‖u‖ + 1 from h₃).le h₄))

theorem recover_positive (x : ℕ → ℂ)
    (h : ∀ 𝒰 : Ultrafilter ℕ, (𝒰 : Filter ℕ) ≤ atTop →
      ∃ a : ℝ, 0 ≤ a ∧ Tendsto x 𝒰 (𝓝 (a : ℂ))) {η : ℝ} (he : 0 < η) :
    ∀ᶠ N in atTop, ∃ t : ℝ, 0 ≤ t ∧ ‖x N - t‖ ≤ η := by
  by_contra bad
  rw [not_eventually] at bad
  let B := {N | ¬∃ t : ℝ, 0 ≤ t ∧ ‖x N - t‖ ≤ η}
  haveI : (atTop ⊓ 𝓟 B).NeBot := frequently_iff_neBot.mp bad
  let 𝒰 := Ultrafilter.of (atTop ⊓ 𝓟 B)
  have hu : (𝒰 : Filter ℕ) ≤ atTop ⊓ 𝓟 B := Ultrafilter.of_le _
  obtain ⟨t,ht,hx⟩ := h 𝒰 (hu.trans inf_le_left)
  have hb : ∀ᶠ N in (𝒰 : Filter ℕ), N ∈ B := (hu.trans inf_le_right) (mem_principal_self B)
  obtain ⟨N,hN,h₁⟩ := (hb.and (hx.eventually (Metric.ball_mem_nhds _ he))).exists
  change x N ∈ Metric.ball (t : ℂ) η at h₁
  rw [Metric.mem_ball,dist_eq_norm] at h₁
  exact hN ⟨t,ht,h₁.le⟩

#print axioms PairedWords.recover_bound
#print axioms PairedWords.recover_positive

end PairedWords
end
