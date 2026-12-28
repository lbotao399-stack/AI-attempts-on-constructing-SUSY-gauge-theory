import EdgeLimits

/-! # The positive-time continuation is the limit of the unsmeared point blocks -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}


set_option maxHeartbeats 400000
open Metric Compose
open Continuum (Ops Sector Motion Generators Charges PointFamily)
variable {J : JointSpectrum H} {s : Sector J.resolution.smooth}
    {d e r : ℝ} {z w : ℂ} {X Y : Ops J.resolution.smooth}
    {G : Module.End ℂ J.resolution.smooth}
local notation "Oph" => H →L[ℂ] H

variable (hc : ∀ e, 0 ≤ e → J.cut e = s.P e) (hd : 0 < d)

variable {K L : ℝ} {k l : ℕ}

theorem edge_both {E : Type} [NormedAddCommGroup E] [CompleteSpace E]
    {F : ℕ → E} {A : ℕ → ℕ → E} {B : ℕ → E} {c : ℝ}
    (he : ∀ᶠ i in atTop, ∀ j, ‖F j - A i j‖ ≤ c / (i:ℝ))
    (ha : ∀ᶠ i in atTop, Tendsto (A i) atTop (𝓝 (B i))) :
    ∃ u, Tendsto F atTop (𝓝 u) ∧ Tendsto B atTop (𝓝 u) := by
  have h : CauchySeq B := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hδ := show 0 < ε/4 by positivity
    have ht := (tendsto_const_nhds (x := c)).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have close : ∀ᶠ i in atTop, ∀ᶠ j in atTop, dist (F j) (B i) < ε/2 := by
      filter_upwards [he,ha,ht.eventually (gt_mem_nhds hδ)] with i hi hk h1
      filter_upwards [Metric.tendsto_nhds.mp hk _ hδ] with j h2
      have a : dist (F j) (A i j) ≤ c / i := by rw [dist_eq_norm]; exact hi j
      change c / i < ε/4 at h1
      linarith [dist_triangle (F j) (A i j) (B i)]
    obtain ⟨N,hN⟩ := eventually_atTop.1 close
    refine ⟨N,fun i hi k hk => ?_⟩
    obtain ⟨j,hj,hl⟩ := ((hN i hi).and (hN k hk)).exists
    rw [dist_comm] at hj
    linarith [dist_triangle (B i) (F j) (B k)]
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete h
  exact ⟨u,edge_diagonal he ha hu,hu⟩

theorem edge_positive {X Y : ℕ → Ops J.resolution.smooth} {A B : ℝ → Oph}
    (hX : ∀ j, cutGrowth s (X j) K k) (hY : ∀ j, cutGrowth s (Y j) L l)
    (ha : ∀ e, 0 < e → Tendsto (fun j => cutAt s e (X j)) atTop (𝓝 (A e)))
    (hb : ∀ e, 0 < e → Tendsto (fun j => cutAt s e (Y j)) atTop (𝓝 (B e)))
    {t : ℝ} (ht : 0 < t) :
    ∃ u, Tendsto (fun j => edgeProduct hc hd (X j) (Y j) t) atTop (𝓝 u) ∧
      Tendsto (fun i : ℕ => edgeStage J d (A i) (B i) t) atTop (𝓝 u) := by
  apply edge_both (A := fun (i j : ℕ) => edgeStage J d (cutAt s i (X j)) (cutAt s i (Y j)) t)
    (c := 2 * edgePrice K L (k+l) / t^(k+l+2))
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop d),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1:ℝ))] with i hi hi'
    intro j
    have hp : 0 ≤ (t:ℂ).re := ht.le
    rw [edgeProduct,byOrder,if_pos hp,div_right_comm,le_div_iff₀' (by positivity)]
    exact edgeStage_error hc hd (hX j) (hY j) hp hi hi'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0:ℝ))] with i hi
  exact ((((tendsto_const_nhds.mul (ha _ hi)).mul tendsto_const_nhds).mul
    (hb _ hi)).mul tendsto_const_nhds)

#print axioms XuGap.EnergyUnits.edge_both
#print axioms XuGap.EnergyUnits.edge_positive

end EnergyUnits
end XuGap
