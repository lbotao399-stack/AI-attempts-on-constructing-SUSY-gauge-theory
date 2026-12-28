import ConeProbability

/-! # Incoming curves for the full sequence of angular estimates -/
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
open Metric
open scoped ENNReal

variable {w u : Momentum} {s : ℝ}

theorem cone_start (hw : ‖w‖ = 1) (u : Momentum) : cone_direction w 0 u = w := by
  simp [cone_direction,cone_point,radial,hw]

theorem cone_upper (h₀ : w 0 = 0) (hu : 0 < u 0) (hs : s ∈ Ioc (0:ℝ) 1) :
    cone_direction w s u ∈ upper_cap := by
  have m : 0 < cone_point w s u 0 := by
    change 0 < (1-s)*w 0 + s*u 0
    rw [h₀,mul_zero,zero_add]
    exact mul_pos hs.1 hu
  have nz : cone_point w s u ≠ 0 := fun k => m.ne' (by rw [k]; rfl)
  have p := norm_pos_iff.mpr nz
  constructor
  · rw [cone_direction,radial,norm_smul,Real.norm_of_nonneg (inv_pos.mpr p).le,
      inv_mul_cancel₀ p.ne']
  exact mul_pos (inv_pos.mpr p) m

theorem cone_smooth (hw : ‖w‖ = 1) (h₀ : w 0 = 0) (hu : 0 < u 0) (n : ℕ)
    (hs : s ∈ Icc (0:ℝ) 1) :
    ContDiffAt ℝ n (fun t => cone_direction w t u) s := by
  have nz : cone_point w s u ≠ 0 := by
    rcases eq_or_lt_of_le hs.1 with rfl | a
    · simpa [cone_point] using norm_ne_zero_iff.mp (show ‖w‖ ≠ 0 by rw [hw]; norm_num)
    intro h
    have v := (cone_upper h₀ hu ⟨a,hs.2⟩).1
    simp [cone_direction,radial,h] at v
  have f : ContDiffAt ℝ n (fun t => cone_point w t u) s := by
    unfold cone_point
    exact (((contDiff_const.sub contDiff_id).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)).contDiffAt
  exact ((f.norm ℝ nz).inv (norm_ne_zero_iff.mpr nz)).smul f

theorem cone_continuous (hw : ‖w‖ = 1) (h₀ : w 0 = 0) (hu : 0 < u 0) :
    ContinuousOn (fun s => cone_direction w s u) (Icc (0:ℝ) 1) ∧
    MapsTo (fun s => cone_direction w s u) (Icc (0:ℝ) 1) (sphere (0:Momentum) 1) := by
  refine ⟨fun s hs => (cone_smooth hw h₀ hu 1 hs).continuousAt.continuousWithinAt,?_⟩
  intro s hs
  rw [mem_sphere,dist_zero_right]
  rcases eq_or_lt_of_le hs.1 with rfl | a
  · exact (congrArg norm (cone_start hw u)).trans hw
  exact (cone_upper h₀ hu ⟨a,hs.2⟩).1

/-- On a single selected curve the weighted errors tend to zero. The
direction of the curve can depend on the starting sequence. -/
theorem cone_sequence {G : Type} [NormedAddCommGroup G]
    {f : ℝ → Momentum → G} (h : small_upper f) (hw : ‖w‖ = 1) (h₀ : w 0 = 0)
    {v : ℕ → ℝ} (hv : Tendsto v atTop atTop) :
    ∃ (u : Momentum) (k : ℕ → ℕ) (r : ℕ → ℝ → ℝ), u ∈ ball (0:Momentum) 1 ∧
      0 < u 0 ∧ StrictMono k ∧
      Tendsto (fun n => ∫ s, ‖r n s‖ ∂cone_interval) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, Integrable (r n) cone_interval ∧
        ∀ᵐ s ∂cone_interval, s^4 * ‖f (v (k n)) (cone_direction w s u)‖ ≤ ‖r n s‖ := by
  obtain ⟨r,a,b⟩ := h
  have m := cone_in_measure hw a (b.mono fun _ h => ⟨h.1,h.2.mono fun _ x => x.1⟩)
  obtain ⟨k,hk,hc⟩ := (m.comp hv).exists_seq_tendsto_ae
  have h₁ := (hv.comp hk.tendsto_atTop).eventually b
  obtain ⟨l,hl⟩ := eventually_atTop.1 h₁
  have e : ∀ᵐ u ∂cone_law, ∀ n : ℕ, l ≤ n →
      Integrable (fun s => cone_weight w (r (v (k n))) (s,u)) cone_interval ∧
      ∀ᵐ s ∂cone_interval, 0 ≤ r (v (k n)) (cone_direction w s u) ∧
      (cone_direction w s u ∈ upper_cap →
        ‖f (v (k n)) (cone_direction w s u)‖ ≤ r (v (k n)) (cone_direction w s u)) := by
    rw [ae_all_iff]
    intro n
    by_cases hn : l ≤ n
    · have d := hl n hn
      have j := (cone_integral hw d.1 (d.2.mono fun _ p => p.1)).1
      filter_upwards [j,cone_ae hw d.2] with u hu hb
      exact fun _ => ⟨hu,hb⟩
    exact Eventually.of_forall fun _ hn' => False.elim (hn hn')
  obtain ⟨u,hu,hp,hm,he⟩ := cone_positive (hc.and e)
  refine ⟨u,k,fun n s => cone_weight w (r (v (k n))) (s,u),hu,hp,hk,hm,?_⟩
  filter_upwards [eventually_ge_atTop l] with n hn
  refine ⟨(he n hn).1,?_⟩
  filter_upwards [(he n hn).2,ae_restrict_mem measurableSet_Ioc] with s hs hI
  apply (mul_le_mul_of_nonneg_left (hs.2 (cone_upper h₀ hp hI)) (pow_nonneg hI.1.le 4)).trans
  exact le_abs_self _

#print axioms XuGap.EnergyUnits.cone_start
#print axioms XuGap.EnergyUnits.cone_upper
#print axioms XuGap.EnergyUnits.cone_smooth
#print axioms XuGap.EnergyUnits.cone_continuous
#print axioms XuGap.EnergyUnits.cone_sequence

end EnergyUnits
end XuGap
