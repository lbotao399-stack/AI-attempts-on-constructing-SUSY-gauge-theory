import TargetReconstruction.Statements.Identities

namespace TargetReconstruction.SectorIdentity
open Paper Filter Topology TopologicalSpace SchwartzMap
open scoped SchwartzMap
noncomputable section

/-- A countable set can approximate any finite set of records in second countable metric spaces. -/
private theorem samples {A J : Type} [Countable J] {B : J → Type}
    [∀ i, MetricSpace (B i)] [∀ i, SecondCountableTopology (B i)] (Φ : A → ∀ i, B i) :
    ∃ D : Set A, D.Countable ∧ ∀ a : A, ∀ s : Finset J, ∀ δ : ℝ, 0 < δ →
      ∃ t ∈ D, ∀ i ∈ s, dist (Φ t i) (Φ a i) < δ := by
  letI : TopologicalSpace A := TopologicalSpace.induced Φ inferInstance
  haveI : SecondCountableTopology A := TopologicalSpace.secondCountableTopology_induced _ _ Φ
  obtain ⟨D, cD, dD⟩ := TopologicalSpace.exists_countable_dense A
  refine ⟨D, cD, fun a s δ hδ => ?_⟩
  have ho : ∀ i ∈ s, {t : A | dist (Φ t i) (Φ a i) < δ} ∈ 𝓝 a := by
    intro i _
    have hi : Continuous fun t : A => Φ t i := (continuous_apply i).comp continuous_induced_dom
    exact (hi.dist continuous_const).continuousAt.eventually_lt continuousAt_const
      (by rw [dist_self]; exact hδ)
  obtain ⟨t, ht, htD⟩ := mem_closure_iff_nhds.1 (dD a) _ ((Finset.iInter_mem_sets s).2 ho)
  refine ⟨t, htD, fun i hi => ?_⟩
  have hi' := Set.mem_iInter₂.1 ht i hi
  exact hi'

private abbrev Ball (r : ℕ) := ↥(Metric.closedBall (0 : Space) (r : ℝ))
private instance (r : ℕ) : CompactSpace (Ball r) :=
  isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)

private abbrev Jet (n : ℕ) := Space [×n]→L[ℝ] ℂ

private def record (f : Test) (i : (ℕ × ℕ) × ℕ) : ℝ × C(Ball i.2, Jet i.1.2) :=
  (SchwartzMap.seminorm ℂ (i.1.1+1) i.1.2 f,
    ⟨fun x => ‖x.val‖ ^ i.1.1 • iteratedFDeriv ℝ i.1.2 f x.val,
      (continuous_subtype_val.norm.pow _).smul
        (((f.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast le_top)).comp continuous_subtype_val)⟩)

/-- The next weight controls the tail of the derivative outside a ball. -/
private theorem tail_bound (f : Test) (q : ℕ × ℕ) (x : Space) (δ : ℝ)
    (h : SchwartzMap.seminorm ℂ (q.1+1) q.2 f < δ * ‖x‖) :
    ‖x‖ ^ q.1 * ‖iteratedFDeriv ℝ q.2 f x‖ ≤ δ := by
  have h' := (SchwartzMap.le_seminorm ℂ (q.1+1) q.2 f x).trans_lt h
  rw [pow_succ, mul_right_comm] at h'
  exact (lt_of_mul_lt_mul_right h' (norm_nonneg _)).le

/-- Nearby records on a sufficiently large ball control a Schwartz seminorm. -/
private theorem record_bound (f t : Test) (q : ℕ × ℕ) (r : ℕ) (δ : ℝ) (hd : 0 < δ)
    (hr : SchwartzMap.seminorm ℂ (q.1+1) q.2 f + δ ≤ δ * r)
    (h : dist (record t (q,r)) (record f (q,r)) < δ) :
    SchwartzMap.seminorm ℂ q.1 q.2 (f - t) ≤ δ + δ := by
  rw [Prod.dist_eq, max_lt_iff] at h
  refine SchwartzMap.seminorm_le_bound ℂ q.1 q.2 (f - t) (by positivity) fun x => ?_
  have hsub : iteratedFDeriv ℝ q.2 (f - t) x = iteratedFDeriv ℝ q.2 f x - iteratedFDeriv ℝ q.2 t x := by
    have h1 : ((f - t : Test) : Space → ℂ) = (f : Space → ℂ) + (-(t : Space → ℂ)) := by
      funext y; exact sub_eq_add_neg _ _
    have h3 : ContDiff ℝ q.2 (-(t : Space → ℂ)) := (t.smooth _).neg
    rw [h1, iteratedFDeriv_add_apply ((f.smooth _).contDiffAt) h3.contDiffAt,
      iteratedFDeriv_neg_apply, sub_eq_add_neg]
  rw [hsub]
  by_cases hx : x ∈ Metric.closedBall (0 : Space) (r : ℝ)
  · have h2 := (ContinuousMap.dist_apply_le_dist (f := (record t (q,r)).2)
        (g := (record f (q,r)).2) ⟨x,hx⟩).trans h.2.le
    rw [dist_comm, dist_eq_norm] at h2
    change ‖‖x‖ ^ q.1 • iteratedFDeriv ℝ q.2 f x - ‖x‖ ^ q.1 • iteratedFDeriv ℝ q.2 t x‖ ≤ δ at h2
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)] at h2
    exact h2.trans (le_add_of_nonneg_right hd.le)
  · rw [mem_closedBall_zero_iff, not_le] at hx
    have ht : SchwartzMap.seminorm ℂ (q.1+1) q.2 t - SchwartzMap.seminorm ℂ (q.1+1) q.2 f < δ :=
      lt_of_le_of_lt (le_abs_self _) (by rw [← Real.dist_eq]; exact h.1)
    have ha := hr.trans_lt (mul_lt_mul_of_pos_left hx hd)
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ ‖x‖ ^ q.1)).trans ?_
    rw [mul_add]
    exact add_le_add (tail_bound f q x δ (by linarith)) (tail_bound t q x δ (by linarith))

/-- The derivative approximation from lattice_gap_dag_20261229/LatticeDag/SectorNodes.lean gives separability by also recording one higher weight. -/
theorem test_separable : SeparableSpace Test := by
  haveI : ∀ n : ℕ, FiniteDimensional ℝ (Jet n) := fun n =>
    Module.Finite.of_injective (ContinuousMultilinearMap.toMultilinearMapLinear :
      Jet n →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin n => Space) ℂ)
      ContinuousMultilinearMap.toMultilinearMap_injective
  haveI : ∀ n : ℕ, ProperSpace (Jet n) := fun n => FiniteDimensional.proper ℝ _
  haveI : ∀ n : ℕ, SecondCountableTopology (Jet n) := fun n => inferInstance
  obtain ⟨D, cD, hD⟩ := samples (B := fun i : (ℕ × ℕ) × ℕ => ℝ × C(Ball i.2, Jet i.1.2)) record
  refine (separableSpace_iff Test).2 ⟨D, cD, fun f => ?_⟩
  rw [mem_closure_iff_nhds_basis ((schwartz_withSeminorms ℂ Space ℂ).hasBasis_ball (x := f))]
  rintro ⟨s, ε⟩ hε
  change 0 < ε at hε
  let δ := ε / 4
  have hd : 0 < δ := by unfold δ; positivity
  choose r hr using fun q : ℕ × ℕ => exists_nat_ge ((SchwartzMap.seminorm ℂ (q.1+1) q.2 f + δ) / δ)
  obtain ⟨t, ht, h⟩ := hD f (s.image fun q => (q, r q)) δ hd
  refine ⟨t, ht, ?_⟩
  rw [Seminorm.mem_ball, map_sub_rev]
  refine lt_of_le_of_lt (Seminorm.finset_sup_apply_le (a := δ + δ) (by positivity) fun q hq => ?_)
    (by change δ + δ < ε; unfold δ; linarith)
  exact record_bound f t q (r q) δ hd ((div_le_iff₀' hd).mp (hr q))
    (h _ (Finset.mem_image_of_mem _ hq))

end
end TargetReconstruction.SectorIdentity
