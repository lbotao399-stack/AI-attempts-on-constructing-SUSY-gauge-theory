import ChargeLimit.JostLimit
import ChargeLimit.TiedIntegral

/-! Recover at one point the chart value of a partially closed
word. All the smearing tests used here are tensor products. -/
noncomputable section
open Paper Filter MeasureTheory Metric
open scoped Topology
namespace ChargeLimit.Rotation
open Ordered Reconstruction Wedge
variable {k : ℕ} {x : Points k} {D : Data} {l : Fin k → Paper.Field} {θ : ℝ}

lemma probes_compact (x : Points k) (n : ℕ) (a : Fin k) :
    HasCompactSupport (⇑(Wedge.probes x n a)) :=
  ((Wedge.bump (x a) n).hasCompactSupport_normed (μ:=volume)).comp_left
    (g:=Complex.ofReal) (by simp)

lemma probes_supported {U : Set (Points k)} (h : U ∈ 𝓝 x) :
    ∀ᶠ n in atTop, tsupport (packet (Wedge.probes x n)) ⊆ U := by
  obtain ⟨δ,hδ,hu⟩ := nhds_basis_closedBall.mem_iff.mp h
  filter_upwards [(node_tendsto.mono_right nhdsWithin_le_nhds).eventually
    (gt_mem_nhds hδ)] with n hn
  exact Set.Subset.trans (closure_minimal (fun _ hy =>
    mem_closedBall.mpr ((probes_near x hy).trans hn.le)) isClosed_closedBall) hu

lemma product_limit {U : Set (Points k)} (ho : IsOpen U) (hx : x ∈ U)
    {g : Points k → ℂ} (hg : ContinuousOn g U) :
    Tendsto (fun n => ∫ y, packet (Wedge.probes x n) y * g y) atTop (𝓝 (g x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨r,hr,hh⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (ho.mem_nhds hx))
    (ε/2) (half_pos hε)
  filter_upwards [probes_supported (ho.mem_nhds hx),
    (node_tendsto.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hr)] with n hs hn
  refine lt_of_le_of_lt (probe_estimate x n _ _ _ ?_
    (fun y hy => (hh (hy.trans_lt hn)).le)) (half_lt_self hε)
  have hc : Continuous (fun y => packet (Wedge.probes x n) y * g y) := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : y ∈ tsupport (packet (Wedge.probes x n))
    · exact (packet_smooth _).continuous.continuousAt.mul
        (hg.continuousAt (ho.mem_nhds (hs hy)))
    apply (continuousAt_const (y:=(0:ℂ))).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    exact (mul_eq_zero_of_left hz _).symm
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.mul_right
    (packet_compact (probes_compact x n)))

lemma angle_point (hd : Envelope D) (he : FixedOrder D l θ) (j : Fin k)
    (σ : Equiv.Perm (Fin k)) (hx : tied j 1 0 (x ∘ σ) ∈ window θ id) :
    Tendsto (fun n => partialMoment D l (Wedge.probes x n ∘ σ) j 1) atTop
      (𝓝 (along D l θ id (tied j 1 0 (x ∘ σ)))) := by
  let g := fun y : Points k => tied j 1 0 (y ∘ σ)
  have hg : Continuous g := (tied_continuous j 1).comp
    (continuous_const.prodMk (continuous_pi fun a => continuous_apply (σ a)))
  have ho := (window_open θ id).preimage hg
  have hp : x ∈ g ⁻¹' window θ id := hx
  have ha : ContinuousOn (along D l θ id ∘ g) (g ⁻¹' window θ id) :=
    (along_diff hd.regular l θ id).continuousOn.comp hg.continuousOn (Set.mapsTo_preimage _ _)
  apply (product_limit ho hp ha).congr'
  filter_upwards [probes_supported (ho.mem_nhds hp)] with n hn
  exact (angle_value hd he (probes_compact x n) j zero_le_one σ (fun _ hy => hn hy)).symm

end ChargeLimit.Rotation
