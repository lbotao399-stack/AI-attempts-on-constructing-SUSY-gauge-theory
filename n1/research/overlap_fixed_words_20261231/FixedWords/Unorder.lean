import LatticeDag.Ordered.Root

/-! Reflection and many-field transfer using fixed words only (Ordered.Bridge, Ordered.Large). -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open LatticeDag.Ordered XuGap.ActualFiniteSU2OverlapU01

variable {tr : Trajectory}

theorem many_N {D : Notes tr} {R z} (h0 : ∀ i N V, z i N V 0 = 0) (hc : ContactIsLowerN (tr := massless tr) D.G R z D.R D.z)
    (h : ManyFieldsO D) : FieldNodes.ManyFields (swap D R z) := by
  intro A hA
  obtain ⟨C, K, r, h⟩ := h A hA
  refine ⟨|C| + 1, K, r, ?_⟩
  filter_upwards [h, hc.tendsto, tr.side_lim.eventually_gt_atTop 0] with i h1 h2 hs ε w ε0 ε1 hw hi hp
  let σ : Test → ℝ := fun f => (Finset.range (r + 1)).sup (SchwartzMap.seminorm ℂ 0) f
  have σ0 : ∀ f, 0 ≤ σ f := fun f => apply_nonneg _ _
  have eK : 0 < ε ^ K := pow_pos ε0 K
  have c0 : ∀ c : ℝ, 0 ≤ c → ∀ p : Mark, 0 ≤ c / ε ^ K * σ p.2 := fun c hc p => mul_nonneg (div_nonneg hc eK.le) (σ0 _)
  by_cases hz : ∃ p ∈ w, p.2 = 0
  · refine Eventually.of_forall fun N => ?_
    change ‖wordVal R z i N w‖ ≤ _
    rw [wordVal_zero h0 i N hz, norm_zero]
    exact mul_nonneg (Real.exp_pos _).le (prod_mono w fun p _ => ⟨c0 (|C| + 1) (by positivity) p, le_rfl⟩).1
  push_neg at hz
  set b := Real.exp (|C| * tr.side i ^ 4) * (w.map fun p => |C| / ε ^ K * σ p.2).prod
  set b' := Real.exp ((|C| + 1) * tr.side i ^ 4) * (w.map fun p => (|C| + 1) / ε ^ K * σ p.2).prod with hb'
  have m := prod_mono (f := fun p => |C| / ε ^ K * σ p.2) (g := fun p => (|C| + 1) / ε ^ K * σ p.2) w fun p _ =>
    ⟨c0 _ (abs_nonneg C) p, mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) eK.le) (σ0 _)⟩
  have pos : 0 < (w.map fun p => (|C| + 1) / ε ^ K * σ p.2).prod := List.prod_pos fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact mul_pos (div_pos (by positivity) eK) (sup_pos r (hz p hp))
  have lt : b < b' := (mul_le_mul_of_nonneg_left m.2 (Real.exp_pos _).le).trans_lt
    (mul_lt_mul_of_pos_right (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right (by linarith) (pow_pos hs 4))) pos)
  have le : Real.exp (C * tr.side i ^ 4) * (w.map fun p => C / ε ^ K * σ p.2).prod ≤ b := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, Real.abs_exp]
    refine mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) (le_of_eq ?_) (abs_nonneg _) (Real.exp_pos _).le
    clear * - eK σ0
    induction w with
    | nil => simp
    | cons p w ih =>
      simp only [List.map_cons, List.prod_cons, abs_mul, abs_div, abs_of_pos eK, abs_of_nonneg (σ0 p.2)]
      rw [ih]
  filter_upwards [h1 ε w ε0 ε1 hw hi hp, Metric.tendsto_nhds.1 (h2 ε w (fun p hp => hA _ (hw p hp)) ε0 hi hp) (b' - b) (by linarith)] with N x y
  rw [dist_zero_right] at y
  change ‖wordVal R z i N w‖ ≤ b'
  have := norm_add_le (wordO D.R D.z i N w) (wordVal R z i N w - wordO D.R D.z i N w)
  rw [add_sub_cancel] at this
  have x' := x.trans le
  linarith


theorem reflection_N {D : Notes tr} {R z}
    (hθ : ∀ μ, ∀ V ∈ D.G, D.θ μ V ∈ D.G) (hc : ContactIsLowerN (tr := massless tr) D.G R z D.R D.z) (h : ReflectionPositiveO D) : ReflectionPositive (swap D R z) := by
  filter_upwards [h, hc.tendsto] with i h hc μ δ hδ n w hw c η hη
  have t : ∀ s s', Tendsto (fun N => wordVal R z i N (reflW D.θ μ (w s) ++ w s') - wordO D.R D.z i N (reflW D.θ μ (w s) ++ w s'))
      atTop (𝓝 0) := fun s s' => by
    obtain ⟨a1, a2, a3, a4⟩ := hw s
    obtain ⟨b1, b2, b3, b4⟩ := hw s'
    have in1 : Inside tr i δ (reflW D.θ μ (w s)) := fun p hp x hx ν => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
      have := a2 q hq _ (reflT_supp hx) ν
      rw [BoundsSplit.flip_apply] at this
      split at this
      · rwa [abs_neg] at this
      · exact this
    refine hc δ _ (fun p hp => ?_) hδ (fun p hp => ?_) ?_
    · rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
        exact hθ _ _ (a1 q hq)
      · exact b1 p hp
    · rcases List.mem_append.1 hp with hp | hp
      · exact in1 p hp
      · exact b2 p hp
    · refine List.pairwise_append.2 ⟨?_, b4, fun p hp q hq x hx y hy => ?_⟩
      · unfold reflW
        rw [List.pairwise_reverse, List.pairwise_map]
        refine a4.imp fun {p q} hpq x hx y hy => ?_
        have := hpq.symm _ (reflT_supp hx) _ (reflT_supp hy)
        rwa [← map_sub, LinearIsometryEquiv.norm_map] at this
      · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hp)
        have h1 := a3 p' hp' _ (reflT_supp hx)
        have h2 := b3 q hq y hy
        rw [BoundsSplit.flip_apply, if_pos rfl] at h1
        have := PiLp.norm_apply_le (x - y) μ
        rw [PiLp.sub_apply, Real.norm_eq_abs] at this
        refine le_trans ?_ this
        rw [le_abs]; right; linarith
  have t' : Tendsto (fun N => ∑ s, ∑ s', star (c s) * c s' * (wordVal R z i N (reflW D.θ μ (w s) ++ w s') -
      wordO D.R D.z i N (reflW D.θ μ (w s) ++ w s'))) atTop (𝓝 0) := by
    have := tendsto_finset_sum Finset.univ fun s _ => tendsto_finset_sum Finset.univ fun s' _ => (t s s').const_mul (star (c s) * c s')
    simpa using this
  filter_upwards [h μ δ hδ n w hw c (η / 2) (by linarith), (Metric.tendsto_nhds.1 t') (η / 2) (by linarith)] with N h1 h2
  obtain ⟨t, h0, h1⟩ := h1
  refine ⟨t, h0, ?_⟩
  rw [dist_zero_right] at h2
  simp only [mul_sub, Finset.sum_sub_distrib] at h2
  have := norm_add_le (∑ s, ∑ s', star (c s) * c s' * wordO D.R D.z i N (reflW D.θ μ (w s) ++ w s') - t)
    ((∑ s, ∑ s', star (c s) * c s' * wordVal R z i N (reflW D.θ μ (w s) ++ w s')) -
      ∑ s, ∑ s', star (c s) * c s' * wordO D.R D.z i N (reflW D.θ μ (w s) ++ w s'))
  rw [add_comm, sub_add_sub_cancel] at this
  change ‖∑ s, ∑ s', star (c s) * c s' * wordVal R z i N (reflW D.θ μ (w s) ++ w s') - t‖ ≤ η
  linarith

end FixedWords

#print axioms FixedWords.many_N
#print axioms FixedWords.reflection_N
