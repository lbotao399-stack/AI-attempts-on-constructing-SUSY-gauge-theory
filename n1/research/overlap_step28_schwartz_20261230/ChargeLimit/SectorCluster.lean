import ChargeLimit.LargeAverage

/-! Strong convergence of normalized translation averages on words in
each vacuum sector. No spectral assumption is used. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped InnerProductSpace Topology
namespace ChargeLimit.GNS.Realization
open Physical Ordered Spectral
variable {T : QuantumTheory} (W : SectorBase T)

lemma average_differences (f : Test) {d : Formal} (hd : d ∈ differences) :
    Tendsto (fun n => (translations W).average f n (evaluation (kinBase W) d))
      atTop (𝓝 0) := by
  induction hd using Submodule.span_induction with
  | mem d hd =>
    obtain ⟨a,u,rfl⟩ := hd
    simp only [map_sub,move]
    have he := (translations W).average_difference f a (evaluation (kinBase W) u)
    simp only [map_sub] at he
    exact he
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [map_add]
    simpa only [add_zero] using hx.add hy
  | smul z x _ hx =>
    simp only [map_smul]
    simpa only [smul_zero] using hx.const_smul z

lemma average_center (h : Ergodic (entry (vacuumNumber (kinBase W)))) (f : Test) (u : Formal) :
    Tendsto (fun n => (translations W).average f n (evaluation (kinBase W)
      (center (entry (vacuumNumber (kinBase W))) u))) atTop (𝓝 0) := by
  let v := center (entry (vacuumNumber (kinBase W))) u
  let C := ‖f.toLp 1 volume‖
  let E := evaluation (kinBase W)
  let A := (translations W).average f
  have hc : 0 ≤ C := norm_nonneg _
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε/2/(C+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨d,hm,he⟩ := h u δ hd
  have ha : ‖E (v-d)‖ < δ := by
    apply (sq_lt_sq₀ (norm_nonneg _) hd.le).mp
    rw [← inner_self_eq_norm_sq (𝕜:=ℂ)]
    exact (congrArg Complex.re (pairing _ _ _)).trans_lt he
  have ht := (average_differences W f hm).norm
  rw [norm_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε))] with n hn
  rw [dist_zero_right]
  have hb : ‖A n (E (v-d))‖ < ε/2 := by
    apply lt_of_le_of_lt ((A n).le_of_opNorm_le ((translations W).average_bound f n) _)
    have he' := (lt_div_iff₀ (by positivity : 0 < C+1)).mp ha
    change C * _ < _
    nlinarith [norm_nonneg (E (v-d))]
  change ‖A n (E v)‖ < ε
  rw [map_sub,map_sub] at hb
  exact (norm_le_norm_sub_add (A n (E v)) (A n (E d))).trans_lt
    ((add_lt_add hb hn).trans_eq (add_halves ε))

theorem average_word (h : Ergodic (entry (vacuumNumber (kinBase W))))
    {f : Test} (hf : (∫ x, f x) = 1) (w : Word) :
    Tendsto (fun n => (translations W).average f n (vec (kinBase W) w)) atTop
      (𝓝 (vacuumNumber (kinBase W) w • T.vacuum)) := by
  have he := average_center W h f (ket w)
  have hv (n : ℕ) : (translations W).average f n (vec (kinBase W) []) = T.vacuum :=
    (translations W).average_fixed hf n (v:=T.vacuum) (fun x => W.vacuum_invariant x 1)
  simp only [center,gram_ket,entry,map_sub,map_smul,evaluation_ket,hv] at he
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_zero_iff_norm_tendsto_zero.mp he)

end ChargeLimit.GNS.Realization
