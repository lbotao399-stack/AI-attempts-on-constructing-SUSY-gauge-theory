import ConeIntegral

/-! # Selecting an incoming direction in the open half ball -/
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

theorem cone_mass_nonneg (w : Momentum) (r : Momentum → ℝ) (u : Momentum) :
    0 ≤ cone_mass w r u := integral_nonneg (fun _ => norm_nonneg _)

theorem cone_in_measure (hw : ‖w‖ = 1) {r : ℝ → Momentum → ℝ}
    (a : Tendsto (fun t => ∫ v, r t v ∂direction_law) atTop (𝓝 0))
    (b : ∀ᶠ t in atTop, Integrable (r t) direction_law ∧
      ∀ᵐ v ∂direction_law, 0 ≤ r t v) :
    TendstoInMeasure cone_law (fun t => cone_mass w (r t)) atTop (fun _ => 0) := by
  letI := cone_prob
  rw [tendstoInMeasure_iff_norm]
  intro ε he
  have z := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (a.div_const ε)
  simp only [Function.comp_def,zero_div,ENNReal.ofReal_zero] at z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z
    (Eventually.of_forall (fun _ => zero_le _)) ?_
  filter_upwards [b] with t ht
  obtain ⟨_,v,f⟩ := cone_integral hw ht.1 ht.2
  have h := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (cone_mass_nonneg w (r t))) v ε
  have k := ENNReal.ofReal_le_ofReal ((le_div_iff₀' he).mpr (h.trans f))
  rw [ofReal_measureReal] at k
  simpa only [sub_zero, Real.norm_of_nonneg (cone_mass_nonneg w (r t) _)] using k

theorem cone_positive {p : Momentum → Prop} (a : ∀ᵐ v ∂cone_law, p v) :
    ∃ u, u ∈ ball (0:Momentum) 1 ∧ 0 < u 0 ∧ p u := by
  let v := (2:ℝ)⁻¹ • EuclideanSpace.single (0:Fin 4) (1:ℝ)
  have hv : v ∈ ball (0:Momentum) 1 := by
    rw [mem_ball,dist_zero_right]
    norm_num [v,norm_smul,EuclideanSpace.norm_single]
  have ht : 0 < v 0 := by
    change 0 < (2:ℝ)⁻¹ * EuclideanSpace.single (0:Fin 4) (1:ℝ) 0
    simp
  have m : {x : Momentum | 0 < x 0} ∈ 𝓝 v :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0:Fin 4)).continuous).mem_nhds ht
  have c : (volume (ball (0:Momentum) 1))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr measure_ball_lt_top.ne
  have b : ∀ᵐ x ∂(volume : Measure Momentum).restrict (ball 0 1), p x :=
    (Measure.absolutelyContinuous_smul c).ae_le a
  have k := ae_restrict_iff' measurableSet_ball |>.mp b
  by_contra hn
  have e : ∀ᵐ x : Momentum ∂volume, x ∉ ball (0:Momentum) 1 ∩ {y : Momentum | 0 < y 0} := by
    filter_upwards [k] with x hx
    exact fun h => hn ⟨x,h.1,h.2,hx h.1⟩
  exact (Measure.measure_pos_of_mem_nhds volume
    (inter_mem (isOpen_ball.mem_nhds hv) m)).ne' (by simpa only [not_not,setOf_mem_eq] using ae_iff.mp e)

#print axioms XuGap.EnergyUnits.cone_mass_nonneg
#print axioms XuGap.EnergyUnits.cone_in_measure
#print axioms XuGap.EnergyUnits.cone_positive

end EnergyUnits
end XuGap
