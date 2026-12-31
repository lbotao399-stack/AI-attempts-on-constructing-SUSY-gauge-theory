import ChargeLimit.MeanProjection

/-! Finite witnesses for a norm bound on the full invariant subspace.
A single quadrature at a single radius dominates the projected norm.
No rate, choice of sector or assumption on the multiplicity is needed. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.GNS
open Physical Cells Ordered Realization Vacua

lemma average_project {T : QuantumTheory} (W : SectorBase T) (x : T.H) :
    Tendsto (fun n => (translations W).average (tile standard) n x) atTop
      (𝓝 (project W x:T.H)) := by
  let f := tile standard
  let C := ‖f.toLp 1 volume‖
  let A := (translations W).average f
  let y : T.H := project W x
  let E := evaluation (kinBase W)
  have hc : 0 ≤ C := norm_nonneg _
  have hy (n : ℕ) : A n y = y :=
    (translations W).average_fixed (tile_integral standard) n (project W x).property
  obtain ⟨d,hm,ht⟩ := project_differences W x
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/2/(C+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨k,hk⟩ := (Metric.tendsto_nhds.mp ht _ hd).exists
  rw [dist_comm,dist_eq_norm] at hk
  have hl := (average_differences W f (hm k)).norm
  rw [norm_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds (half_pos hε))] with n hn
  have hb : ‖A n (x-y-E (d k))‖ < ε/2 := by
    apply lt_of_le_of_lt ((A n).le_of_opNorm_le ((translations W).average_bound f n) _)
    have he := (lt_div_iff₀ (by positivity : 0 < C+1)).mp hk
    change ‖x-y-E (d k)‖ * (C+1) < ε/2 at he
    change C * _ < _
    nlinarith [norm_nonneg (x-y-E (d k))]
  rw [dist_eq_norm]
  rw [map_sub,map_sub,hy] at hb
  exact (norm_le_norm_sub_add (A n x-y) (A n (E (d k)))).trans_lt
    ((add_lt_add hb hn).trans_eq (add_halves ε))

variable {m : Word → ℂ} (h : LocalMoments m)
include h

theorem LocalMoments.sweep_limits (v : Formal) :
    (∀ n : ℕ, Tendsto (fun j => square m (sweep v n j)) atTop (𝓝 (radiusSquare m v n))) ∧
      Tendsto (radiusSquare m v) atTop (𝓝 (fixedSquare m v)) := by
  obtain ⟨T,W,_,he⟩ := h.cyclic
  rw [← he,all_projections W]
  constructor
  · intro n
    rw [radiusSquare,(sweep_tend W v n).limUnder_eq]
    exact sweep_tend W v n
  exact ((average_project W (evaluation (kinBase W) v)).norm.pow 2).congr'
    (Eventually.of_forall fun n => (sweep_tend W v n).limUnder_eq.symm)

theorem LocalMoments.sweep_iff (v : Formal) (c : ℝ) :
    fixedSquare m v ≤ c ↔
      ∀ r : ℕ, ∃ n j : ℕ, square m (sweep v n j) < c + node r := by
  constructor
  · intro he r
    obtain ⟨hi,ho⟩ := h.sweep_limits v
    have ha := he.trans_lt (lt_add_of_pos_right c (node_pos r))
    obtain ⟨n,hn⟩ := (ho.eventually (gt_mem_nhds ha)).exists
    exact ⟨n,((hi n).eventually (gt_mem_nhds hn)).exists⟩
  intro he
  by_contra! ht
  have ht' : Tendsto node atTop (𝓝 0) := node_tendsto.mono_right nhdsWithin_le_nhds
  obtain ⟨r,hr⟩ := (ht'.eventually (gt_mem_nhds (sub_pos.mpr ht))).exists
  change node r < fixedSquare m v - c at hr
  obtain ⟨n,j,hj⟩ := he r
  have hb := h.fixed_difference v (sweep_difference v n j)
  rw [sub_sub_cancel] at hb
  linarith

end ChargeLimit.GNS
