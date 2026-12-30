import Recon.Stmt.Family

/-! # The node `Montel`: one subsequence for countably many bounded sequences of holomorphic functions

The functions of one family are equicontinuous on the disk by Cauchy's estimate, so their closure in `C(ball, ℂ)` is compact (Arzela-Ascoli).
The product over the countable index is compact and first countable, so sequentially compact: this gives one subsequence for all indices. -/

noncomputable section
open MeasureTheory Filter Set Topology

namespace Recon.Family

/-- Cauchy's estimate: a bounded holomorphic function is Lipschitz near each point, with a constant that depends only on the bound. -/
theorem cauchy_lipschitz {R r B : ℝ} {z₀ : ℂ} (hr : 0 < r) (sub : Metric.ball z₀ (2 * r) ⊆ Metric.ball 0 R) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (hB : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖f z‖ ≤ B) {z : ℂ} (hz : z ∈ Metric.ball z₀ r) :
    ‖f z - f z₀‖ ≤ B / (r / 2) * ‖z - z₀‖ := by
  have cl {w : ℂ} (hw : w ∈ Metric.ball z₀ r) : Metric.closedBall w (r / 2) ⊆ Metric.ball 0 R := fun v hv => sub <| by
    have h1 := Metric.mem_ball.1 hw
    have h2 := Metric.mem_closedBall.1 hv
    exact Metric.mem_ball.2 (by linarith [dist_triangle v w z₀])
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := Metric.ball z₀ r) (fun w hw => ?_) (fun w hw => ?_) (convex_ball _ _)
    (Metric.mem_ball_self hr) hz
  · exact hf.differentiableAt (Metric.isOpen_ball.mem_nhds (cl hw (Metric.mem_closedBall_self (by positivity))))
  · exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) (hf.diffContOnCl_ball (cl hw))
      fun v hv => hB v (cl hw (Metric.sphere_subset_closedBall hv))

/-- The closure of a bounded family of holomorphic functions is compact in `C(ball, ℂ)`. -/
theorem compact_family {ι : Type*} {R B : ℝ} (f : ι → ℂ → ℂ) (hf : ∀ n, DifferentiableOn ℂ (f n) (Metric.ball 0 R))
    (hB : ∀ n, ∀ z ∈ Metric.ball (0 : ℂ) R, ‖f n z‖ ≤ B) (u : ι → C(Metric.ball (0 : ℂ) R, ℂ)) (hu : ∀ n z, u n z = f n z) :
    IsCompact (closure (range u)) := by
  haveI : LocallyCompactSpace (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball.locallyCompactSpace
  haveI : T2Space (UniformOnFun (Metric.ball (0 : ℂ) R) ℂ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (sUnion_eq_univ_iff.2 fun z => ⟨{z}, isCompact_singleton, rfl⟩)
  have emb : IsClosedEmbedding (UniformOnFun.ofFun {K : Set (Metric.ball (0 : ℂ) R) | IsCompact K} ∘
      (fun g : C(Metric.ball (0 : ℂ) R, ℂ) => (g : Metric.ball (0 : ℂ) R → ℂ))) :=
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (fun K hK => hK) emb (fun K _ => Equicontinuous.equicontinuousOn (fun z₀ => ?_) K)
    fun K _ z _ => ⟨Metric.closedBall 0 B, isCompact_closedBall _ _, ?_⟩
  · obtain ⟨ρ, hρ, sub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball z₀.1 z₀.2
    refine Metric.equicontinuousAt_of_continuity_modulus (F := fun (k : range u) (z : Metric.ball (0 : ℂ) R) => k.1 z)
      (fun z : Metric.ball (0 : ℂ) R => B / (ρ / 2 / 2) * ‖(z : ℂ) - z₀‖) ?_ ?_
    · have : Continuous fun z : Metric.ball (0 : ℂ) R => B / (ρ / 2 / 2) * ‖(z : ℂ) - z₀‖ := by fun_prop
      simpa using this.tendsto z₀
    · filter_upwards [Metric.ball_mem_nhds z₀ (half_pos hρ)] with z hz
      rintro ⟨_, n, rfl⟩
      change dist (u n z₀) (u n z) ≤ _
      rw [dist_comm, dist_eq_norm, hu, hu]
      exact cauchy_lipschitz (half_pos hρ) (by rwa [mul_div_cancel₀ ρ two_ne_zero]) (hf n) (hB n) hz
  · rintro _ ⟨n, rfl⟩
    rw [mem_closedBall_zero_iff, hu]
    exact hB n z z.2

theorem montel : Montel := by
  classical
  intro R G B _ h
  haveI : LocallyCompactSpace (Metric.ball (0 : ℂ) R) := Metric.isOpen_ball.locallyCompactSpace
  haveI : SigmaCompactSpace (Metric.ball (0 : ℂ) R) := sigmaCompactSpace_of_locallyCompact_secondCountable
  haveI : FirstCountableTopology C(Metric.ball (0 : ℂ) R, ℂ) := UniformSpace.firstCountableTopology _
  let u (a N : ℕ) : C(Metric.ball (0 : ℂ) R, ℂ) := ⟨fun z => G a N z, (h a N).1.continuousOn.restrict⟩
  have cpt : IsCompact (Set.pi univ fun a => closure (range (u a))) :=
    isCompact_univ_pi fun a => compact_family (G a) (fun N => (h a N).1) (fun N => (h a N).2) (u a) fun _ _ => rfl
  obtain ⟨g, _, c, hc, t⟩ := cpt.isSeqCompact (x := fun N a => u a N) fun N a _ => subset_closure (mem_range_self N)
  let g' (a : ℕ) (z : ℂ) : ℂ := if hz : z ∈ Metric.ball (0 : ℂ) R then g a ⟨z, hz⟩ else 0
  have loc (a : ℕ) : TendstoLocallyUniformlyOn (fun j => G a (c j)) (g' a) atTop (Metric.ball 0 R) := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    have := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 (tendsto_pi_nhds.1 t a)
    have e : g' a ∘ ((↑) : Metric.ball (0 : ℂ) R → ℂ) = g a := funext fun z => dif_pos z.2
    rw [e]
    exact this
  exact ⟨c, hc, g', fun a => ⟨(loc a).differentiableOn (.of_forall fun j => (h a (c j)).1) Metric.isOpen_ball, loc a⟩⟩

example : Montel := montel

end Recon.Family
#print axioms Recon.Family.montel
