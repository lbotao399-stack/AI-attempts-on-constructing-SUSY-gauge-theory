import PhysicalSector.Energy
import Recon.Proof.Montel

/-! On the normalized disk a bound above implies equicontinuity at fixed
period. Compactness in the real coupling then turns pointwise tail lower
bounds into one uniform bound. -/
noncomputable section
open Filter Set Topology LatticeGap LatticeDag.Energy
namespace PhysicalSector

theorem finite_lower {H : ℕ → ℝ → Prop}
    (mono : ∀ i x y, x ≤ y → H i y → H i x) (k : ℕ)
    (h : ∀ i < k, ∃ a > 0, H i a) : ∃ a > 0, ∀ i < k, H i a := by
  induction k with
  | zero => exact ⟨1, one_pos, fun i hi => (Nat.not_lt_zero i hi).elim⟩
  | succ k ih =>
    obtain ⟨b, pos, old⟩ := ih fun i hi => h i (by omega)
    obtain ⟨d, pd, last⟩ := h k (by omega)
    refine ⟨min b d, lt_min pos pd, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|rfl
    · exact mono _ _ _ (min_le_left _ _) (old i lt)
    · exact mono _ _ _ (min_le_right _ _) last

theorem all_cutoffs (f : ℕ → ℝ) (p : ∀ N, 0 < f N) (h : ∃ a > 0, ∀ᶠ N in atTop, a ≤ f N) :
    ∃ a > 0, ∀ N, a ≤ f N := by
  obtain ⟨a, pos, t⟩ := h
  obtain ⟨k, hk⟩ := eventually_atTop.1 t
  obtain ⟨b, pb, e⟩ := finite_lower (H := fun i x => x ≤ f i)
    (fun _ _ _ h' e' => h'.trans e') k fun i _ => ⟨f i, p i, le_rfl⟩
  refine ⟨min b a, lt_min pb pos, fun i => ?_⟩
  rcases lt_or_ge i k with l|l
  · exact (min_le_left _ _).trans (e i l)
  · exact (min_le_right _ _).trans (hk i l)

theorem compact_lower {I : Set ℝ} (hc : IsCompact I) {f : ℕ → ℝ → ℝ}
    (eq : ∀ x ∈ I, ∀ ε > 0, ∀ᶠ y in 𝓝 x, ∀ N, |f N y - f N x| < ε)
    (h : ∀ x ∈ I, ∃ a > 0, ∀ N, a ≤ f N x) :
    ∃ a > 0, ∀ N, ∀ x ∈ I, a ≤ f N x := by
  by_contra! no
  choose N x hx bad using fun j : ℕ => no (1 / ((j : ℝ) + 1)) (by positivity)
  obtain ⟨y, hy, c, sc, cy⟩ := hc.isSeqCompact hx
  obtain ⟨a, pa, b⟩ := h y hy
  have z := tendsto_one_div_add_atTop_nhds_zero_nat.comp sc.tendsto_atTop
  obtain ⟨j, hj, dj⟩ := ((z.eventually (gt_mem_nhds (half_pos pa))).and
    (cy.eventually (eq y hy _ (half_pos pa)))).exists
  change 1 / ((c j : ℝ) + 1) < a/2 at hj
  have r : |f (N (c j)) (x (c j)) - f (N (c j)) y| < a/2 := dj _
  linarith [(abs_lt.mp r).1, b (N (c j)), bad (c j)]

variable {fam : CouplingFamily} {S : Disk fam}

theorem disk_control (size : PartitionSize S) (i : ℕ) (x : ℝ) (hx : x ∈ fam.I) (ε : ℝ)
    (he : 0 < ε) : ∀ᶠ y : ℝ in 𝓝 x, ∀ N,
      |(S.F i N y).re - (S.F i N x).re| < ε ∧ |(S.FP i N y).re - (S.FP i N x).re| < ε := by
  obtain ⟨M, hM⟩ := size
  let r := S.R / 4
  have hr : 0 < r := by unfold r; linarith [S.pos]
  have ax : ‖(x : ℂ)‖ ≤ S.R / 8 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (S.lo.trans hx.1)]
    exact hx.2.trans S.hi
  have sub : Metric.ball (x : ℂ) (2*r) ⊆ Metric.ball (0 : ℂ) S.R := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    unfold r at hz
    have t := norm_add_le (z - (x : ℂ)) (x : ℂ)
    rw [sub_add_cancel] at t
    linarith [S.pos]
  let B := Real.exp (M * S.L i ^ 4)
  have c : Continuous (fun y : ℝ => B / (r/2) * ‖(y : ℂ) - x‖) := by fun_prop
  have d : Tendsto (fun y : ℝ => B / (r/2) * ‖(y : ℂ) - x‖) (𝓝 x) (𝓝 0) := by
    simpa using c.tendsto x
  filter_upwards [d.eventually (gt_mem_nhds he),
    Complex.continuous_ofReal.continuousAt (x := x) (Metric.ball_mem_nhds _ hr)] with y hy near
  have e (f : ℂ → ℂ) (df : DifferentiableOn ℂ f (Metric.ball 0 S.R))
      (bf : ∀ z ∈ Metric.ball (0 : ℂ) S.R, ‖f z‖ ≤ B) :
      |(f y).re - (f x).re| < ε := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans_lt
      ((Recon.Family.cauchy_lipschitz hr sub df bf near).trans_lt hy)
  intro N
  obtain ⟨a, b, l⟩ := hM i N
  exact ⟨e _ a (fun z hz => (l z hz).1), e _ b (fun z hz => (l z hz).2)⟩

#print axioms PhysicalSector.finite_lower
#print axioms PhysicalSector.all_cutoffs
#print axioms PhysicalSector.compact_lower
#print axioms PhysicalSector.disk_control
end PhysicalSector
