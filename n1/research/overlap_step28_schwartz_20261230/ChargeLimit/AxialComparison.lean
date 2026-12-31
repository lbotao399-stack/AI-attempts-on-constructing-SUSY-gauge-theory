import ChargeLimit.PairCriterion

/-! A two-point comparison alone suffices under the axial frame
hypothesis. No estimate on a reflected double, or on odd four-point
kernels, occurs in this theorem. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.Free
open Ordered Physical Tubes

def PairComparison (L : Regulators) (g : Test) (r z : ℕ → ℝ) : Prop :=
  (∀ q, 0 < r q) ∧ Tendsto r atTop (𝓝[>] 0) ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ q in atTop, ∃ᶠ n in atTop,
      ‖normPair (L.finiteTable n) g (r q) (z q) - mean g‖ ≤ ε

variable {L : Regulators} {g : Test} {r z : ℕ → ℝ}

theorem LatticeComparison.pair_only (p : LatticeComparison L g r z) : PairComparison L g r z :=
  ⟨p.pos,p.scale,fun ε he => (p.two ε he).mono fun _ h => h.frequently⟩

theorem PairComparison.window (p : PairComparison L g r z) (hc : L.Converges)
    (hg : Probe g) (hm : Matched r z) : PairWindow L g 2 := by
  obtain ⟨β,K,hk,hb,hz⟩ := hm
  have hn := normalization_limit hk hb hz
  have ha := inv_ne_zero (mul_pos slope_pos hk).ne'
  have hp : Tendsto (fun q => normPair L.table g (r q) (z q)) atTop (𝓝 (mean g)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [p.2.2 _ (half_pos he)] with q hq
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (le_of_tendsto_of_frequently
      ((pair_limit hc hg (p.1 q) (z q)).sub_const (mean g)).norm hq) (half_lt_self he)
  apply (pair_criterion hc hg.toBefore).mpr
  refine ⟨r,(((slope*K)⁻¹ : ℝ):ℂ)^2 * mean g,p.2.1,
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast ha)) hg.mean_ne,?_⟩
  apply (((Complex.continuous_ofReal.continuousAt.tendsto.comp hn).pow 2).mul hp).congr'
  filter_upwards [hn.eventually (isOpen_ne.mem_nhds ha)] with q hq
  apply normalize_pair _ _ (p.1 q)
  intro he
  exact hq (by simp [normalization,he])

theorem construct_pair (B : TestFamily) (h : AxialLimit L) (hg : Probe g) (hm : Matched r z)
    (hp : PairComparison L g r z) (hw : Passes B (measurements B L.table)) :
    Paper.SuperYangMills :=
  h.construct B hg.toBefore hg.integral (by norm_num) (hp.window h.converges hg hm) hw

end ChargeLimit.Free
