import LapZeros

/-!
# A Hilbert-valued analytic limit fixed by eventual values on infinitely many interior nodes
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open Complex Metric
namespace LocalHankel
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable [CompleteSpace H] {R M : ℝ}

theorem limit {F : ℕ → ℂ → H} {D : Set ℂ} (p : 0 < R) (q : 0 ≤ M)
    (d : ∀ n, Differentiable ℂ (F n)) (b : ∀ n z, ‖z‖ ≤ R → ‖F n z‖ ≤ M)
    (i : D.Infinite) (s : ∀ z ∈ D, ‖z‖ ≤ R/8)
    (e : ∀ z ∈ D, ∃ v, ∀ᶠ n in atTop, F n z = v) :
    ∃ G : ℂ → H, DifferentiableOn ℂ G (ball 0 (R/4)) ∧
      ∀ z ∈ ball (0 : ℂ) (R/4), Tendsto (fun n => F n z) atTop (𝓝 (G z)) := by
  have k : UniformCauchySeqOn F atTop (ball 0 (R/4)) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε a
    have y : Tendsto (fun n : ℕ => (M+M) * (1/2:ℝ)^n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (M+M)
    obtain ⟨k,hk⟩ := (y.eventually (gt_mem_nhds a)).exists
    obtain ⟨E,j,t⟩ := i.exists_subset_card_eq k
    have ev : ∀ᶠ n in atTop, ∀ z ∈ E, ∀ m ≥ n, F m z = F n z := by
      apply (eventually_all_finset E).mpr
      intro z hz
      obtain ⟨v,hv⟩ := e z (j hz)
      obtain ⟨n,hn⟩ := eventually_atTop.1 hv
      exact (eventually_ge_atTop n).mono fun m hm l hl =>
        (hn l (hm.trans hl)).trans (hn m hm).symm
    obtain ⟨N,hN⟩ := ev.exists
    refine ⟨N,fun m hm n hn z hz => ?_⟩
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ hk
    rw [← t]
    apply zeros p E (add_nonneg q q) ((d m).sub (d n)) _ _ (mem_ball_zero_iff.mp hz).le
    · intro x hx
      exact (norm_sub_le _ _).trans (add_le_add (b _ _ hx) (b _ _ hx))
    · intro x hx
      exact ⟨s x (j hx), sub_eq_zero.mpr ((hN x hx m hm).trans (hN x hx n hn).symm)⟩
  have w : TendstoUniformlyOn F (fun x => limUnder atTop fun n => F n x) atTop (ball 0 (R/4)) :=
    k.tendstoUniformlyOn_of_tendsto (fun _ hx => (k.cauchySeq hx).tendsto_limUnder)
  exact ⟨_,w.tendstoLocallyUniformlyOn.differentiableOn
    (Eventually.of_forall fun n => (d n).differentiableOn) isOpen_ball,fun _ hx => w.tendsto_at hx⟩

#print axioms LocalHankel.limit
end LocalHankel
