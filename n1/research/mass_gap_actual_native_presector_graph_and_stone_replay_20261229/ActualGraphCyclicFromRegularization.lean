import XuGap.ContinuumDomain
import XuGap.RealCutoff
noncomputable section
open Filter Topology Set
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (B:ℕ→H→ₗ[ℂ]S.resolution.smooth)
  (hBound:∀ n m,∃ C:ℝ,0≤C∧∀ w:H,S.resolution.pieces.p m (B n w)≤C*‖w‖)
  (hApprox:∀ v:S.resolution.smooth,∀ m,
    Tendsto (fun n=>S.resolution.pieces.p m (B n v-v)) atTop (𝓝 0))
include hDense hBound hApprox in
-- The natural seminorm index is explicit; no arbitrary graph topology.
theorem actualGraphCyclic_of_regularizing_words
    (hWord:∀ (n:ℕ) (w:S.resolution.smooth),w∈F.generated→∀ (m:ℕ) (ε:ℝ),0<ε→
      ∃ z∈F.generated,S.resolution.pieces.p m (z-B n w)<ε):F.cyclic:=by
  intro v m
  have hδ (ε:ℝ) (hε:0<ε):∃ z∈F.generated,S.resolution.pieces.p m (z-v)<ε:=by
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
        _=ε/3:=by
          field_simp [show C+1≠0 by positivity]; ring
    have hbu:S.resolution.pieces.p m (B n u-B n v)<ε/3:=by
      rw [←map_sub]
      exact (hb _).trans_lt hc
    obtain ⟨z,hz,hr⟩:=hWord n u hu m (ε/3) (by positivity)
    refine ⟨z,hz,?_⟩
    rw [show z-v=(z-B n u)+(B n u-B n v)+(B n v-v) by abel]
    exact ((map_add_le_add _ _ _).trans (add_le_add_right (map_add_le_add _ _ _) _)).trans_lt
      (by linarith)
  choose z hz hrate using fun n:ℕ=>hδ (1/(1+(n:ℝ))) (by positivity)
  refine ⟨fun n=>⟨z n,hz n⟩,?_⟩
  apply squeeze_zero (fun _=>apply_nonneg _ _) (fun n=>(hrate n).le)
  simpa [add_comm] using tendsto_one_div_add_atTop_nhds_zero_nat
#print axioms XuGap.actualGraphCyclic_of_regularizing_words
end XuGap
