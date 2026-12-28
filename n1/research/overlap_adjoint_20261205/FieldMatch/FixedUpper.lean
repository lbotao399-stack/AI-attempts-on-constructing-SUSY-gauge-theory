import FixedWeight

/-! # A decaying weighted operator gives a decaying reflected majorant -/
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

omit [CompleteSpace H] in
theorem fixed_reading_upper (hg : S.cut 0 Ω = Ω) {t s K : ℝ} (hs : s ∈ Ioc (0:ℝ) 1)
    (hk : 1 ≤ K) {Y : H →L[ℂ] H}
    (h : S.cut K * Y * S.cut K = heatDamp S n * R t K * heatDamp S n) :
    fixedReading S Ω R t s K ≤ (Real.exp 1 * n.factorial * (‖Y‖ * ‖Ω‖))^2 / s^(n*2) := by
  have kp := zero_le_one.trans hk
  have e := congrArg (fun T : H →L[ℂ] H => T Ω) h
  simp only [ContinuousLinearMap.mul_apply,S.cut_ground hg kp,fixed_weight_ground hg] at e
  have cost : ‖heatDamp S n (R t K Ω)‖ ≤ ‖Y‖ * ‖Ω‖ := by
    rw [← e]
    exact ((S.cut K).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (S.cut_band K).contraction).trans (Y.le_opNorm _))
  rw [fixedReading,← fixed_weight_recover S hs n,ContinuousLinearMap.mul_apply,pow_mul,
    ← div_pow]
  have sp := hs.1
  refine pow_le_pow_left₀ (norm_nonneg _) (((S.read _).le_opNorm _).trans ?_) 2
  rw [← div_mul_eq_mul_div]
  exact mul_le_mul (S.cost (fixed_symbol hs n) _ (fixed_symbol_bound hs n)) cost
    (norm_nonneg _) (by positivity)

omit [CompleteSpace H] in
theorem fixed_necessary (hg : S.cut 0 Ω = Ω) (hc : heatCompatible S R)
    (ctrl : fixedControl S R b) : fixedScalar S Ω R ((b+1)*2) := by
  let n := b+1
  let A := fun t => (Real.exp 1 * n.factorial * (‖heatOperator S R b t‖ * ‖Ω‖))^2
  let G := fun t s : ℝ => A t / s^(n*2)
  have val (t : ℝ) (s : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) : s^(n*2) * G t s = A t := by
    unfold G
    rw [mul_div_cancel₀ _ (pow_ne_zero _ hs.1.ne')]
  apply fixed_test_scalar hg hc
  refine ⟨G,?_,?_⟩
  · filter_upwards [ctrl.2.1] with t ht
    refine ⟨?_,fun s hs K hk => fixed_reading_upper hg hs hk (ht.2 K (zero_lt_one.trans_le hk))⟩
    have a : IntegrableOn (fun _ : ℝ => A t) (Ioc 0 1) volume :=
      integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)
    apply a.congr_fun _ measurableSet_Ioc
    exact fun s hs => (val t s hs).symm
  have h : Tendsto A atTop (𝓝 0) := by
    have k := (((ctrl.2.2.1.norm.mul_const ‖Ω‖).const_mul (Real.exp 1 * n.factorial)).pow 2)
    simpa only [norm_zero,zero_mul,mul_zero,zero_pow (by decide : 2 ≠ 0)] using k
  refine h.congr' (Eventually.of_forall fun t => ?_)
  have a := setIntegral_congr_fun (μ := volume) measurableSet_Ioc (val t)
  rw [setIntegral_const,Measure.real,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal zero_le_one,
    one_smul] at a
  exact a.symm

#print axioms XuGap.EnergyUnits.fixed_reading_upper
#print axioms XuGap.EnergyUnits.fixed_necessary

end EnergyUnits
end XuGap
