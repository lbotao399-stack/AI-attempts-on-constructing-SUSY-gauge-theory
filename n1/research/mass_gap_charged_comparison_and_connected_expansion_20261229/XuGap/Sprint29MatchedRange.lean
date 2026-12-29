import XuGap.Sprint29RelativeLift

/-!
# Critical detuning and compactness of the localized source

The partial inverse can send a single local column to a delocalized
near-resonant wave with nonvanishing norm. Instead extract the *source*.
The range projections are contractions, and the limiting free column only
has to solve the projected equation on localized sources.
-/

noncomputable section

open Filter Topology

namespace XuGap.Sprint29

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {C : ℝ}

/-- The weight is fixed in centered coordinates. The image of the closed
ball itself is compact. For a decaying diagonal weight this follows by
finite truncations and the finite partial sums test for the limit. -/
structure MatchedLimit (b : ℕ → Box E F C) where
  free : E →L[ℝ] F
  field : E →L[ℝ] F
  proj : F →L[ℝ] F
  localizer : F →L[ℝ] F
  fixed : ∀ n, (b n).weight = localizer
  compact : IsCompact (localizer '' Metric.closedBall 0 C)
  free_lim : ∀ z, Tendsto (fun n => (b n).base z) atTop (𝓝 (free z))
  field_lim : ∀ z, Tendsto (fun n => (b n).target z) atTop (𝓝 (field z))
  proj_lim : ∀ w, Tendsto (fun n => (b n).base ((b n).back w)) atTop (𝓝 (proj w))
  solve : ∀ y, ∃ z, free z = proj (localizer y)

variable {b : ℕ → Box E F C}

theorem Box.target_bound (d : Box E F C) (x : E) :
    ‖d.target x‖ ≤ (1 + C) * ‖d.base x‖ := by
  have h := norm_le_norm_add_norm_sub (d.base x) (d.target x)
  rw [d.split] at h
  rw [add_mul, one_mul]
  exact h.trans (add_le_add le_rfl ((d.weight_le _).trans (d.core_le _)))

/-- A limit of free images is fixed by the limiting range projection.
The original vectors can have unbounded norm. -/
theorem range_closed_along_boxes (m : MatchedLimit b) {x : ℕ → E} {w : F}
    (hw : Tendsto (fun n => (b n).base (x n)) atTop (𝓝 w)) : m.proj w = w := by
  have hp : Tendsto (fun n => (b n).base ((b n).back w)) atTop (𝓝 w) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hd := tendsto_iff_norm_sub_tendsto_zero.mp hw
    have hl := hd.add hd
    rw [zero_add] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun n => norm_nonneg _) (fun n => ?_)
    have htri := dist_triangle ((b n).base ((b n).back w)) ((b n).base (x n)) w
    simp only [dist_eq_norm] at htri
    refine htri.trans (add_le_add ?_ le_rfl)
    calc
      _ = ‖(b n).base ((b n).back (w - (b n).base (x n)))‖ := by
        rw [map_sub, map_sub, (b n).retract]
      _ ≤ ‖w - (b n).base (x n)‖ := (b n).range_le _
      _ = _ := norm_sub_rev _ _
  exact tendsto_nhds_unique (m.proj_lim w) hp

/-- A solution of the limiting free equation is a genuine zero of the
limiting field when the finite target tends to zero. -/
theorem transfer_zero (m : MatchedLimit b) {x : ℕ → E} {z : E}
    (hx : Tendsto (fun n => (b n).base (x n)) atTop (𝓝 (m.free z)))
    (he : Tendsto (fun n => ‖(b n).target (x n)‖) atTop (𝓝 0)) :
    m.field z = 0 := by
  have hd := (hx.sub (m.free_lim z)).norm
  rw [sub_self, norm_zero] at hd
  have hle : ‖m.field z‖ ≤ 0 + (1 + C) * 0 := by
    apply le_of_tendsto_of_tendsto (m.field_lim z).norm (he.add (hd.const_mul (1 + C)))
    filter_upwards with n
    refine (norm_le_norm_add_norm_sub ((b n).target (x n)) ((b n).target z)).trans
      (add_le_add le_rfl ?_)
    rw [← map_sub, ← map_sub]
    exact (b n).target_bound _
  simpa using hle

/-- The compact source argument avoids tightness of finite inverse columns. -/
theorem matched_mode (m : MatchedLimit b) {x : ℕ → E}
    (hone : ∀ n, ‖(b n).base (x n)‖ = 1)
    (he : Tendsto (fun n => ‖(b n).target (x n)‖) atTop (𝓝 0)) :
    ∃ z, ‖m.free z‖ = 1 ∧ m.field z = 0 := by
  let r := fun n => (b n).base (x n) - (b n).target (x n)
  have hr : ∀ n, r n ∈ m.localizer '' Metric.closedBall 0 C := by
    intro n
    refine ⟨(b n).core ((b n).base (x n)), ?_, ?_⟩
    · simpa [Metric.mem_closedBall, hone n] using (b n).core_le ((b n).base (x n))
    · exact (congrArg (fun f : F →L[ℝ] F => f ((b n).core ((b n).base (x n))))
        (m.fixed n).symm).trans ((b n).split (x n)).symm
  obtain ⟨w, ⟨y, _, hy⟩, φ, hφ, hw⟩ := m.compact.tendsto_subseq hr
  have he' := he.comp hφ.tendsto_atTop
  have hv : Tendsto (fun n => (b (φ n)).base (x (φ n))) atTop (𝓝 w) := by
    have ht : Tendsto (fun n => (b (φ n)).target (x (φ n))) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr he'
    simpa [Function.comp_def, r] using hw.add ht
  let sub : MatchedLimit (b ∘ φ) :=
    { m with
      fixed := fun n => m.fixed (φ n)
      free_lim := fun z => (m.free_lim z).comp hφ.tendsto_atTop
      field_lim := fun z => (m.field_lim z).comp hφ.tendsto_atTop
      proj_lim := fun v => (m.proj_lim v).comp hφ.tendsto_atTop }
  have hp : m.proj w = w := range_closed_along_boxes (x := x ∘ φ) sub hv
  obtain ⟨z, hz⟩ := m.solve y
  rw [hy, hp] at hz
  refine ⟨z, ?_, ?_⟩
  · rw [hz]
    exact tendsto_nhds_unique hv.norm (by simpa only [hone] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  · exact transfer_zero (x := x ∘ φ) (z := z) sub (hz.symm ▸ hv) he'

/-- Relative Gram floor for a family with controlled matched exteriors.
Only compactness of sources and the limiting projected solver are used. -/
theorem matched_relative_floor {allowed : ℕ → Box E F C → Prop}
    (clusters : ∀ (side : ℕ → ℕ) (d : ℕ → Box E F C), (∀ k, k ≤ side k) →
      (∀ k, allowed (side k) (d k)) →
      ∃ (φ : ℕ → ℕ) (m : MatchedLimit (d ∘ φ)), StrictMono φ ∧ Function.Injective m.field) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ d, allowed n d →
      ∀ x, γ * ‖d.base x‖ ^ 2 ≤ ‖d.target x‖ ^ 2 := by
  by_contra! h
  have bad : ∀ k : ℕ, ∃ n ≥ k, ∃ d, allowed n d ∧
      ∃ x, ‖d.base x‖ = 1 ∧ ‖d.target x‖ < 1 / ((k : ℝ) + 1) := by
    intro k
    let t := 1 / ((k : ℝ) + 1)
    have ht : 0 < t := by unfold t; positivity
    obtain ⟨n, hn, d, hd, x, hlt⟩ := h (t ^ 2) (by positivity) k
    rw [← mul_pow] at hlt
    have hs : ‖d.target x‖ < t * ‖d.base x‖ := by
      by_contra! hle
      exact (not_le_of_gt hlt) (pow_le_pow_left₀ (by positivity) hle 2)
    have hp := pos_of_mul_pos_right ((norm_nonneg _).trans_lt hs) ht.le
    refine ⟨n, hn, d, hd, ‖d.base x‖⁻¹ • x, ?_, ?_⟩
    · rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
        inv_mul_cancel₀ hp.ne']
    · rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
        ← div_eq_inv_mul, div_lt_iff₀ hp]
      exact hs
  choose side hs d hd x hx he using bad
  have hzero : Tendsto (fun k => ‖(d k).target (x k)‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => norm_nonneg _) (fun k => (he k).le)
  obtain ⟨φ, m, hφ, hinj⟩ := clusters side d hs hd
  obtain ⟨z, hz, hker⟩ := matched_mode (x := x ∘ φ) m (fun n => hx (φ n))
    (hzero.comp hφ.tendsto_atTop)
  have heq : z = 0 := hinj (hker.trans (map_zero m.field).symm)
  rw [heq, map_zero, norm_zero] at hz
  exact zero_ne_one hz

end XuGap.Sprint29

#print axioms XuGap.Sprint29.Box.target_bound
#print axioms XuGap.Sprint29.range_closed_along_boxes
#print axioms XuGap.Sprint29.transfer_zero
#print axioms XuGap.Sprint29.matched_mode
#print axioms XuGap.Sprint29.matched_relative_floor
