import XuGap.CapTurn

/-!
# A section continuous at one specified base point

For each nonzero argument choose the best available level in a decreasing
neighbourhood basis, cutting off the search by the inverse radius.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap


theorem choice_continuous_at_origin {G : Type*} [TopologicalSpace G]
    [FirstCountableTopology G] [One G] {p : ℝ × ℝ → G → Prop} (h : p 0 1)
    (hex : ∀ z, ∃ g, p z g)
    (hs : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), ∃ g ∈ U, p z g) :
    ∃ s, s 0 = 1 ∧ ContinuousAt s 0 ∧ ∀ z, p z (s z) := by
  obtain ⟨V,hV⟩ := exists_antitone_basis (𝓝 (1 : G))
  let S := fun z : ℝ × ℝ =>
    {n : ℕ | ‖z‖ < ((n : ℝ)+1)⁻¹ ∧ ∃ g ∈ V n, p z g}
  have point (z : ℝ × ℝ) :
      ∃ g, p z g ∧ (z = 0 → g = 1) ∧ ∀ n ∈ S z, g ∈ V n := by
    by_cases e : z = 0
    · exact ⟨1, e.symm ▸ h, fun _ => rfl, fun n _ => mem_of_mem_nhds (hV.mem n)⟩
    by_cases q : (S z).Nonempty
    · obtain ⟨b,hb⟩ := exists_nat_gt ‖z‖⁻¹
      have bd : BddAbove (S z) := by
        refine ⟨b, fun n hn => ?_⟩
        have a := (lt_inv_comm₀ (norm_pos_iff.mpr e)
          (show 0 < (n : ℝ)+1 by positivity)).mp hn.1
        exact_mod_cast (by linarith : (n : ℝ) ≤ b)
      obtain ⟨g,hg,hp⟩ := (Nat.sSup_mem q bd).2
      exact ⟨g,hp,fun eq => (e eq).elim,fun _ hn => hV.antitone (le_csSup bd hn) hg⟩
    obtain ⟨g,hp⟩ := hex z
    exact ⟨g,hp,fun eq => (e eq).elim,fun n hn => (q ⟨n,hn⟩).elim⟩
  choose s a b c using point
  refine ⟨s,b 0 rfl,?_,a⟩
  change Tendsto s (𝓝 0) (𝓝 (s 0))
  rw [b 0 rfl, tendsto_iff_forall_eventually_mem]
  intro U hu
  obtain ⟨n,hn⟩ := hV.mem_iff.mp hu
  have j : ∀ᶠ z : ℝ × ℝ in 𝓝 0, ‖z‖ < ((n : ℝ)+1)⁻¹ :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (by change ‖(0 : ℝ × ℝ)‖ < _; rw [norm_zero]; positivity))
  filter_upwards [j, hs _ (hV.mem n)] with z hz hq
  exact hn (c z n ⟨hz,hq⟩)

#print axioms XuGap.choice_continuous_at_origin

end XuGap
