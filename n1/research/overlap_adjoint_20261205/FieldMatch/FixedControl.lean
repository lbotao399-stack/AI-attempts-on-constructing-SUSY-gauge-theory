import FixedBand

/-! # Dyadic reconstruction and fixed compressions without a decay rate -/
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

def fixedControl (S : JointSpectrum H) (R : ℝ → ℝ → H →L[ℂ] H) (b : ℕ) : Prop :=
  fixedBand R b ∧
  (∀ᶠ t in atTop, Tendsto (heatSequence S R b t) atTop (𝓝 (heatOperator S R b t)) ∧
    ∀ d : ℝ, 0 < d → S.cut d * heatOperator S R b t * S.cut d =
      heatDamp S (b+1) * R t d * heatDamp S (b+1)) ∧
  Tendsto (heatOperator S R b) atTop (𝓝 0) ∧
  ∀ d : ℝ, 0 < d → Tendsto (fun t => R t d) atTop (𝓝 0)

omit [CompleteSpace H] in
theorem fixed_band_zero (hc : heatCompatible S R) (h : fixedBand R b)
    {d : ℝ} (hd : 0 < d) : Tendsto (fun t => R t d) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hK := le_max_left (1:ℝ) d
  have hp : 0 < (max 1 d)^b := pow_pos (zero_lt_one.trans_le hK) _
  filter_upwards [h (ε/2/(max 1 d)^b) (by positivity),eventually_ge_atTop 0] with t ht ht'
  rw [dist_zero_right]
  refine lt_of_le_of_lt ((heat_compress hc ht' hd (le_max_right 1 d)).trans (ht _ hK)) ?_
  rw [div_mul_cancel₀ _ hp.ne']
  exact half_lt_self he

theorem fixed_control (hc : heatCompatible S R) (h : fixedBand R b) :
    fixedControl S R b := by
  refine ⟨h,?_,?_,fun _ hd => fixed_band_zero hc h hd⟩
  · filter_upwards [h 1 zero_lt_one,eventually_ge_atTop 0] with t ht ht'
    obtain ⟨Y,hy,_,e⟩ := heat_weighted hc ht' zero_le_one ht
    rw [heatOperator,hy.limUnder_eq]
    exact ⟨hy,e⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hs : 0 < (1:ℝ)+4*2^b := by positivity
  filter_upwards [h (ε/2/(1+4*2^b)) (by positivity),eventually_ge_atTop 0] with t ht ht'
  obtain ⟨Y,hy,k,_⟩ := heat_weighted hc ht' (by positivity) ht
  rw [dist_zero_right,heatOperator,hy.limUnder_eq]
  exact k.trans_lt (by rw [mul_div_cancel₀ _ hs.ne']; exact half_lt_self he)

theorem fixed_ope {hg : S.cut 0 Ω = Ω} (hc : heatCompatible S R)
    (hm : heatMeasured S Ω Q A) (hs : heatShort hg Q R c) (cp : 0 ≤ c)
    (hv : fixedVacuum Ω R n) (hx : heatGrowth R B N m)
    (gap : 4*(N+1) < (b:ℝ)) (nb : n ≤ m+b) :
    fixedControl S R (m+b) :=
  fixed_control hc (fixed_lift hc hm hs cp hv hx gap nb)

#print axioms XuGap.EnergyUnits.fixed_band_zero
#print axioms XuGap.EnergyUnits.fixed_control
#print axioms XuGap.EnergyUnits.fixed_ope

end EnergyUnits
end XuGap
