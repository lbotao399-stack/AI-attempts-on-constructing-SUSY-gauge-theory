import LatticeDag.Witness.Baire
import LatticeDag.Compact

/-! # Bounds on neighbourhoods give bounds by seminorms, and convergence from a countable set -/

noncomputable section
open Filter Topology Function SchwartzMap Set GoT LatticeGap
namespace LatticeDag.ChargeWitness

/-- Test functions that vanish outside `K`. -/
def supp (K : Set E4) : Submodule ℂ Test where
  carrier := {f | ∀ x, x ∉ K → f x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun ha hb x hx => by rw [SchwartzMap.add_apply, ha x hx, hb x hx, add_zero]
  smul_mem' := fun c f hf x hx => by rw [SchwartzMap.smul_apply, hf x hx, smul_zero]

theorem supp_closed (K : Set E4) : IsClosed (supp K : Set Test) := by
  have : (supp K : Set Test) = ⋂ x, ⋂ _ : x ∉ K, {f : Test | f x = 0} := by ext; simp [supp]
  rw [this]
  refine isClosed_iInter fun x => isClosed_iInter fun _ => isClosed_eq ?_ continuous_const
  exact (BoundedContinuousFunction.continuous_eval_const (x := x)).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ E4 ℂ).continuous

theorem supp_iff {K : Set E4} (hK : IsClosed K) (f : Test) : f ∈ supp K ↔ tsupport f ⊆ K :=
  ⟨fun h => closure_minimal (fun x hx => by_contra fun n => hx (h x n)) hK,
    fun h x hx => image_eq_zero_of_nmem_tsupport fun q => hx (h q)⟩

/-- Homogeneity. -/
theorem scale {k : ℕ} (D : Fin k → Submodule ℂ Test) (Λ : MultilinearMap ℂ (fun _ : Fin k => Test) ℂ) (p : Seminorm ℂ Test)
    {δ M : ℝ} (δ0 : 0 < δ) (h : ∀ f : Fin k → Test, (∀ j, f j ∈ D j ∧ p (f j) < δ) → ‖Λ f‖ ≤ M) (f : Fin k → Test)
    (hf : ∀ j, f j ∈ D j) : ‖Λ f‖ ≤ (δ⁻¹) ^ k * M * ∏ j, p (f j) := by
  have key : ∀ ε : ℝ, 0 < ε → ‖Λ f‖ ≤ (δ⁻¹) ^ k * M * ∏ j, (p (f j) + ε) := fun ε ε0 => by
    set a : Fin k → ℝ := fun j => (p (f j) + ε) * δ⁻¹
    have a0 : ∀ j, 0 < a j := fun j => mul_pos (add_pos_of_nonneg_of_pos (apply_nonneg p _) ε0) (inv_pos.2 δ0)
    have e : f = fun j => ((a j : ℝ) : ℂ) • (((a j)⁻¹ : ℝ) : ℂ) • f j := by
      funext j
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (a0 j).ne', Complex.ofReal_one, one_smul]
    have b := h (fun j => (((a j)⁻¹ : ℝ) : ℂ) • f j) fun j => ⟨(D j).smul_mem _ (hf j), by
      rw [map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (a0 j).le), inv_mul_lt_iff₀ (a0 j)]
      have : a j * δ = p (f j) + ε := by simp only [a]; field_simp
      rw [this]; linarith⟩
    have pr : ∏ j, a j = (δ⁻¹) ^ k * ∏ j, (p (f j) + ε) := by
      simp only [a, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
    conv_lhs => rw [e]
    rw [MultilinearMap.map_smul_univ Λ (fun j => ((a j : ℝ) : ℂ)) (fun j => (((a j)⁻¹ : ℝ) : ℂ) • f j), norm_smul, norm_prod]
    simp only [Complex.norm_real, Real.norm_of_nonneg (a0 _).le]
    rw [pr]
    calc _ ≤ ((δ⁻¹) ^ k * ∏ j, (p (f j) + ε)) * M := mul_le_mul_of_nonneg_left b (by
          rw [← pr]; exact Finset.prod_nonneg fun j _ => (a0 j).le)
      _ = _ := by ring
  have t : Tendsto (fun ε : ℝ => (δ⁻¹) ^ k * M * ∏ j, (p (f j) + ε)) (𝓝[>] 0) (𝓝 ((δ⁻¹) ^ k * M * ∏ j, p (f j))) := by
    have c : Continuous fun ε : ℝ => (δ⁻¹) ^ k * M * ∏ j, (p (f j) + ε) := by fun_prop
    simpa using (c.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto t ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε

/-- Convergence for a countable set of test functions gives convergence for all, if the functionals are bounded on a neighbourhood. -/
theorem converge {k : ℕ} (D : Fin k → Submodule ℂ Test) (T : Fin k → Set Test) (hTD : ∀ j, T j ⊆ D j)
    (hT : ∀ j, ∀ s : Finset (ℕ × ℕ), ∀ f ∈ D j, ∀ δ > 0, ∃ t ∈ T j, s.sup (schwartzSeminormFamily ℂ E4 ℂ) (f - t) < δ)
    (Λ : ℕ → MultilinearMap ℂ (fun _ : Fin k => Test) ℂ) {U : Set Test} (hU : U ∈ 𝓝 (0 : Test)) {M : ℝ}
    (hb : ∀ᶠ N in atTop, ∀ f : Fin k → Test, (∀ j, f j ∈ D j ∧ f j ∈ U) → ‖Λ N f‖ ≤ M)
    (hc : ∀ f : Fin k → Test, (∀ j, f j ∈ T j) → ∃ l, Tendsto (fun N => Λ N f) atTop (𝓝 l)) (f : Fin k → Test)
    (hf : ∀ j, f j ∈ D j) : ∃ l, Tendsto (fun N => Λ N f) atTop (𝓝 l) := by
  obtain ⟨s, δ, δ0, hs⟩ := ((schwartz_withSeminorms ℂ E4 ℂ).mem_nhds_iff 0 U).1 hU
  refine LatticeDag.Compact.extend (s.sup (schwartzSeminormFamily ℂ E4 ℂ)) D T hTD (fun j => hT j s) (fun N f => Λ N f) ((δ⁻¹) ^ k * M)
    (Eventually.of_forall fun N f _ a t _ => ?_) ?_ hc f hf
  · have := (Λ N).map_update_sub f a (f a) t
    rw [update_eq_self] at this
    exact this.symm
  · filter_upwards [hb] with N hN f hf
    exact scale D (Λ N) _ δ0 (fun g hg => hN g fun j => ⟨(hg j).1, hs (by
      rw [Seminorm.mem_ball, sub_zero]; exact (hg j).2)⟩) f hf

/-! ## Countably many supports -/

/-- A finite union of small balls around points of a dense sequence. -/
def balls (S : Finset ℕ) (m : ℕ) : Set E4 :=
  ⋃ i ∈ S, Metric.closedBall (TopologicalSpace.denseSeq E4 i) (1 / ((m : ℝ) + 1))

theorem balls_closed (S : Finset ℕ) (m : ℕ) : IsClosed (balls S m) :=
  S.finite_toSet.isClosed_biUnion fun _ _ => Metric.isClosed_closedBall

theorem balls_bounded (S : Finset ℕ) (m : ℕ) : ∃ ρ : ℝ, balls S m ⊆ Metric.closedBall 0 ρ := by
  have : Bornology.IsBounded (balls S m) :=
    (Bornology.isBounded_biUnion S.finite_toSet).2 fun _ _ => Metric.isBounded_closedBall
  exact this.subset_closedBall 0

theorem exists_balls {C : Set E4} (hC : IsCompact C) {ε : ℝ} (m : ℕ) (hm : 2 / ((m : ℝ) + 1) < ε) :
    ∃ S, C ⊆ balls S m ∧ balls S m ⊆ Metric.thickening ε C := by
  have r0 : 0 < 1 / ((m : ℝ) + 1) := by positivity
  have h1 : ∀ x ∈ C, ∃ i, dist x (TopologicalSpace.denseSeq E4 i) < 1 / ((m : ℝ) + 1) := fun x _ => by
    obtain ⟨i, h⟩ := (TopologicalSpace.denseRange_denseSeq E4).exists_dist_lt x r0
    exact ⟨i, h⟩
  let I := {i : ℕ | ∃ x ∈ C, dist x (TopologicalSpace.denseSeq E4 i) < 1 / ((m : ℝ) + 1)}
  obtain ⟨b, bI, bf, bC⟩ := hC.elim_finite_subcover_image (b := I) (c := fun i => Metric.ball (TopologicalSpace.denseSeq E4 i) (1 / ((m : ℝ) + 1)))
    (fun _ _ => Metric.isOpen_ball) fun x hx => by
      obtain ⟨i, hi⟩ := h1 x hx
      exact mem_iUnion₂.2 ⟨i, ⟨x, hx, hi⟩, hi⟩
  refine ⟨bf.toFinset, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (bC hx)
    exact mem_iUnion₂.2 ⟨i, by simpa using hi, Metric.ball_subset_closedBall h⟩
  · obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 hx
    obtain ⟨y, hy, hy'⟩ := bI (by simpa using hi)
    refine Metric.mem_thickening_iff.2 ⟨y, hy, ?_⟩
    have := dist_triangle_right x y (TopologicalSpace.denseSeq E4 i)
    have h' : dist x (TopologicalSpace.denseSeq E4 i) ≤ 1 / ((m : ℝ) + 1) := h
    have : 2 / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by ring
    linarith

/-- Disjoint compact sets lie in disjoint sets of the countable family. -/
theorem separate {k : ℕ} (C : Fin k → Set E4) (hC : ∀ j, IsCompact (C j)) (hd : ∀ i j, i ≠ j → Disjoint (C i) (C j)) :
    ∃ (m : ℕ) (S : Fin k → Finset ℕ), (∀ j, C j ⊆ balls (S j) m) ∧ ∀ i j, i ≠ j → Disjoint (balls (S i) m) (balls (S j) m) := by
  have h1 : ∀ q : Fin k × Fin k, ∃ ε : ℝ, 0 < ε ∧ (q.1 ≠ q.2 → Disjoint (Metric.thickening ε (C q.1)) (Metric.thickening ε (C q.2))) := by
    intro q
    by_cases h : q.1 = q.2
    · exact ⟨1, one_pos, fun n => (n h).elim⟩
    · obtain ⟨δ, δ0, h'⟩ := (hd _ _ h).exists_thickenings (hC _) (hC _).isClosed
      exact ⟨δ, δ0, fun _ => h'⟩
  choose ε ε0 hε using h1
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ q, δ ≤ ε q := by
    rcases isEmpty_or_nonempty (Fin k × Fin k) with h | h
    · exact ⟨1, one_pos, fun q => h.elim q⟩
    · obtain ⟨q, hq⟩ := Finite.exists_min ε
      exact ⟨ε q, ε0 q, hq⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
  have hm' : 2 / ((m : ℝ) + 1) < δ := by
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ δ0] at hm
    nlinarith
  choose S h2 h3 using fun j => exists_balls (hC j) m hm'
  exact ⟨m, S, h2, fun i j n => (hε (i, j) n).mono ((h3 i).trans (Metric.thickening_mono (hδ (i, j)) _))
    ((h3 j).trans (Metric.thickening_mono (hδ (i, j)) _))⟩

end LatticeDag.ChargeWitness
