import FixedControl

/-! # One integral over a fixed interval bounds every vacuum band -/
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

def fixedReading (S : JointSpectrum H) (Ω : H) (R : ℝ → ℝ → H →L[ℂ] H)
    (t s K : ℝ) := ‖S.read (euclidean_wave (s,0)) (R t K Ω)‖^2

def fixedTest (S : JointSpectrum H) (Ω : H) (R : ℝ → ℝ → H →L[ℂ] H) (n : ℕ) : Prop :=
  ∃ G : ℝ → ℝ → ℝ,
    (∀ᶠ t in atTop, IntegrableOn (fun s => s^n * G t s) (Ioc 0 1) volume ∧
      ∀ s ∈ Ioc (0:ℝ) 1, ∀ K : ℝ, 1 ≤ K → fixedReading S Ω R t s K ≤ G t s) ∧
    Tendsto (fun t => ∫ s in Ioc (0:ℝ) 1, s^n * G t s) atTop (𝓝 0)

omit [CompleteSpace H] in
theorem fixed_lower (hg : S.cut 0 Ω = Ω) (hc : heatCompatible S R)
    {t s K : ℝ} (ht : 0 ≤ t) (hk : 1 ≤ K) (hs : 0 ≤ s) (hs' : s ≤ K⁻¹) :
    (‖R t K Ω‖ / Real.exp 1)^2 ≤ fixedReading S Ω R t s K := by
  have kp := zero_lt_one.trans_le hk
  have k := congrArg (fun A : H →L[ℂ] H => A Ω) (hc t ht K K kp le_rfl)
  simp only [ContinuousLinearMap.mul_apply,S.cut_ground hg kp.le] at k
  have a : s*K ≤ 1 := by
    simpa only [inv_mul_cancel₀ kp.ne'] using mul_le_mul_of_nonneg_right hs' kp.le
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ (Real.exp_pos _),mul_comm _ (Real.exp 1)]
  exact (heat_low_vector hs kp.le _ k).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr a) (norm_nonneg _))

theorem fixed_layer {G : ℝ → ℝ} {K a : ℝ} (hk : 1 ≤ K) (ha : 0 ≤ a)
    (hi : IntegrableOn (fun s => s^n * G s) (Ioc 0 1) volume)
    (hn : ∀ s ∈ Ioc (0:ℝ) 1, 0 ≤ G s)
    (h : ∀ s ∈ Ioc (0:ℝ) K⁻¹, a ≤ G s) :
    a ≤ (∫ s in Ioc (0:ℝ) 1, s^n * G s) * (2*K)^(n+1) := by
  have hp := zero_lt_one.trans_le hk
  let d := K⁻¹/2
  have dp : 0 < d := by unfold d; positivity
  have dl : d < K⁻¹ := half_lt_self (by positivity)
  have sub : Ioc d K⁻¹ ⊆ Ioc (0:ℝ) 1 :=
    Ioc_subset_Ioc dp.le (inv_le_one_of_one_le₀ hk)
  have lo : (∫ _ in Ioc d K⁻¹, d^n * a) ≤ (∫ s in Ioc d K⁻¹, s^n * G s) := by
    apply setIntegral_mono_on (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)) (hi.mono_set sub)
      measurableSet_Ioc
    intro s hs
    exact mul_le_mul (pow_le_pow_left₀ dp.le hs.1.le n) (h s ⟨dp.trans hs.1,hs.2⟩)
      ha (pow_nonneg (dp.trans hs.1).le _)
  have hi' : (∫ s in Ioc d K⁻¹, s^n * G s) ≤ (∫ s in Ioc (0:ℝ) 1, s^n * G s) := by
    apply setIntegral_mono_set hi _ (Eventually.of_forall fun _ => @sub _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact mul_nonneg (pow_nonneg hs.1.le _) (hn s hs)
  rw [setIntegral_const,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal
    (sub_nonneg.mpr dl.le),smul_eq_mul,show K⁻¹-d=d by unfold d; ring] at lo
  have e : d * (2*K) = 1 := by unfold d; field_simp; ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (lo.trans hi') (by positivity : 0 ≤ (2*K)^(n+1)))
  exact le_of_eq (calc
    a = (d*(2*K))^(n+1) * a := by rw [e,one_pow,one_mul]
    _ = d * (d^n * a) * (2*K)^(n+1) := by rw [mul_pow,pow_succ d]; ring)

#print axioms XuGap.EnergyUnits.fixed_lower
#print axioms XuGap.EnergyUnits.fixed_layer

end EnergyUnits
end XuGap
