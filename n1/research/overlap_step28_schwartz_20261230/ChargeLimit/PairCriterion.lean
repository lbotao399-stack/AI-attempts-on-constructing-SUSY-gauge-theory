import ChargeLimit.RecurrentPair

/-! The annulus condition exactly characterizes the existence
of a nonzero normalized aggregate pair limit on some scales. -/
noncomputable section
open Paper Filter MeasureTheory Metric
open scoped Topology
namespace ChargeLimit.Ordered
open Physical Tubes
variable {L : Regulators} {g : Test} {b : ℝ}

def PairSample (D : Data) (g : Test) (b : ℝ) : Prop :=
  ∃ (r : ℕ → ℝ) (c : ℂ), Tendsto r atTop (𝓝[>] 0) ∧ c ≠ 0 ∧
    Tendsto (fun q => pairAt D g b (r q)) atTop (𝓝 c)

theorem pair_criterion (h : L.Converges) (hg : Before g) :
    PairWindow L g b ↔ PairSample L.table g b := by
  constructor
  · rintro ⟨r,A,C,hr,ha,hf⟩
    let K := closedBall (0:ℂ) C ∩ {z | A ≤ ‖z‖}
    have hk : IsCompact K := (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const continuous_norm)
    have hm : ∃ᶠ q in atTop, pairAt L.table g b (r q) ∈ K := by
      apply (hf.and_eventually (hr.eventually self_mem_nhdsWithin)).mono
      rintro q ⟨hq,hp⟩
      exact hk.isClosed.mem_of_frequently_of_tendsto
        (hq.mono fun _ hi => ⟨mem_closedBall_zero_iff.mpr hi.2,hi.1⟩) (cutoff_pair h hg hp)
    obtain ⟨c,hc,φ,hφ,ht⟩ := hk.tendsto_subseq' (x:=fun q => pairAt L.table g b (r q)) hm
    exact ⟨r ∘ φ,c,hr.comp hφ.tendsto_atTop,norm_pos_iff.mp (ha.trans_le hc.2),ht⟩
  rintro ⟨r,c,hr,hc,ht⟩
  have hn := norm_pos_iff.mpr hc
  refine ⟨r,‖c‖/2,‖c‖+1,hr,half_pos hn,Eventually.frequently ?_⟩
  have hw : Set.Ioo (‖c‖/2) (‖c‖+1) ∈ 𝓝 ‖c‖ :=
    Ioo_mem_nhds (half_lt_self hn) (by linarith)
  filter_upwards [hr.eventually self_mem_nhdsWithin,ht.norm.eventually hw] with q hq hq'
  apply Eventually.frequently
  filter_upwards [(cutoff_pair (b:=b) h hg (r:=r q) hq).norm.eventually
    (Ioo_mem_nhds hq'.1 hq'.2)] with n hn'
  exact ⟨hn'.1.le,hn'.2.le⟩

end ChargeLimit.Ordered
