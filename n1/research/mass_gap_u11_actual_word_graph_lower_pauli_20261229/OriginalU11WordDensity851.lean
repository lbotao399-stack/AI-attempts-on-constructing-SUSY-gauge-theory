import XuGap.OriginalU11GraphWord851

/-! Noncircular graph density on the original positive-time word
image: use actual time-heat regularization before constructing any
superalgebra or ContinuumFields record. The actual positive-time
words are closed under positive Euclidean translation. -/
noncomputable section
open Filter Topology Set
namespace XuGap.NativeSchwartz
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (S:JointSpectrum H) (W:Submodule ℂ S.resolution.smooth)
  (hDense:Dense (↑(W.map S.resolution.smooth.subtype):Set H))
  (B:ℕ→H→ₗ[ℂ]S.resolution.smooth)
  (hBound:∀ n m,∃ C:ℝ,0≤C∧∀ w:H,S.resolution.pieces.p m (B n w)≤C*‖w‖)
  (hApprox:∀ v:S.resolution.smooth,∀ m,
    Tendsto (fun n=>S.resolution.pieces.p m (B n v-v)) atTop (𝓝 0))
  (hWord:∀ (n:ℕ) (w:S.resolution.smooth),w∈W→B n w∈W)

omit [CompleteSpace H] in
include hDense hBound hApprox hWord in
theorem originalGraphDense_of_heatWords851:OriginalWordGraphDense851 S W:=by
  intro v m
  have hδ (ε:ℝ) (hε:0<ε):∃ z∈W,S.resolution.pieces.p m (z-v)<ε:=by
    have hnear:∀ᶠ n in atTop,S.resolution.pieces.p m (B n v-v)<ε/3:=
      (hApprox v m).eventually (gt_mem_nhds (by positivity:0<ε/3))
    obtain ⟨n,hn⟩:=hnear.exists
    obtain ⟨C,hC,hb⟩:=hBound n m
    have hE:0<ε/(3*(C+1)):=by positivity
    obtain ⟨w,hw,hd⟩:=
      Metric.mem_closure_iff.mp (hDense (v:H)) (ε/(3*(C+1))) hE
    obtain ⟨u,hu,he⟩:=hw
    have hu':‖(u:H)-(v:H)‖<ε/(3*(C+1)):=by
      rw [←he] at hd
      change dist (v:H) (u:H)<_ at hd
      rw [dist_comm,dist_eq_norm] at hd
      exact hd
    have hc:C*‖(u:H)-(v:H)‖<ε/3:=by
      calc
        _≤(C+1)*‖(u:H)-(v:H)‖:=mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _<(C+1)*(ε/(3*(C+1))):=mul_lt_mul_of_pos_left hu' (by positivity)
        _=ε/3:=by field_simp [show C+1≠0 by positivity]; ring
    have hbu:S.resolution.pieces.p m (B n u-B n v)<ε/3:=by
      rw [←map_sub]
      exact (hb _).trans_lt hc
    refine ⟨B n u,hWord n u hu,?_⟩
    rw [show B n u-v=(B n u-B n v)+(B n v-v) by abel]
    exact (map_add_le_add _ _ _).trans_lt (by linarith)
  choose z hz hrate using fun n:ℕ=>hδ (1/(1+(n:ℝ))) (by positivity)
  refine ⟨fun n=>⟨z n,hz n⟩,?_⟩
  apply squeeze_zero (fun _=>apply_nonneg _ _) (fun n=>(hrate n).le)
  simpa [add_comm] using tendsto_one_div_add_atTop_nhds_zero_nat

#print axioms XuGap.NativeSchwartz.originalGraphDense_of_heatWords851
end XuGap.NativeSchwartz
