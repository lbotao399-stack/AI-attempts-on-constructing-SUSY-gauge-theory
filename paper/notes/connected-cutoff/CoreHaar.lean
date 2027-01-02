import HiddenCompare
import YM.Gauge.Size

/-! # Polynomial lower bound on the central sixth moment

Use a shell of radius a / √x in the defining representation. The ambient
packing estimate has real dimension eight and costs the fourth power of x.
All integrals are with respect to the original normalized Haar measure. -/

set_option autoImplicit false
noncomputable section
namespace Paper.Occupied
open ConnectedCutoff MeasureTheory YM.CF
open scoped Matrix.Norms.L2Operator

private theorem core_size_continuous : Continuous size := by
  unfold size
  exact (continuous_subtype_val.sub continuous_const).norm

theorem core_haar_shell {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    (r / 4)^8 ≤ haar.real {g : SU2 | size g ≤ r} := by
  have hd : Module.finrank ℝ SU.group.Mat = 8 := by
    change Module.finrank ℝ (Matrix (Fin 2) (Fin 2) ℂ) = 8
    rw [Module.finrank_matrix,Complex.finrank_real_complex,Fintype.card_fin]
  have h := SU.group.shell_ge r hr hr1
  rw [hd] at h
  have he : {g : SU2 | size g ≤ r} = portLink ⁻¹' SU.group.shell r := by
    ext g
    change size g ≤ r ↔ SU.group.chord (portLink g) ≤ r
    rw [port_chord]
  rw [he,measureReal_def,portLink_preserves.measure_preimage
    (SU.group.shell_meas r).nullMeasurableSet]
  exact h

/-- This form also accepts discontinuous profiles. -/
theorem core_haar_bound {a x A : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hx : 1 ≤ x)
    (hA : 0 ≤ A) {F : SU2 → ℝ} (hi : Integrable F haar) (hn : ∀ g, 0 ≤ F g)
    (hf : ∀ g, size g ≤ a / Real.sqrt x → A ≤ F g) :
    ((a/4)^8 * A) * x ^ (-(4:ℝ)) ≤ ∫ g, F g ∂haar := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hs : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  let r := a / Real.sqrt x
  have hr : 0 < r := div_pos ha (Real.sqrt_pos.mpr hx0)
  have hr1 : r ≤ 1 := (div_le_self ha.le hs).trans ha1
  let E := {g : SU2 | size g ≤ r}
  have hm : MeasurableSet E := (isClosed_le core_size_continuous continuous_const).measurableSet
  have hpow : (r/4)^8 = (a/4)^8 * x ^ (-(4:ℝ)) := by
    have he : (Real.sqrt x)^8 = x^4 := by
      rw [show (8:ℕ) = 2 * 4 by decide,pow_mul,Real.sq_sqrt hx0.le]
    rw [show r/4 = (a/4)/Real.sqrt x by unfold r; ring,
      div_pow,he,Real.rpow_neg hx0.le,Real.rpow_ofNat]
    exact div_eq_mul_inv _ _
  calc
    _ = (r/4)^8 * A := by rw [hpow]; ring
    _ ≤ haar.real E * A := mul_le_mul_of_nonneg_right (core_haar_shell hr hr1) hA
    _ = ∫ _ in E, A ∂haar := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ g in E, F g ∂haar :=
      setIntegral_mono_on (integrable_const A).integrableOn hi.integrableOn hm hf
    _ ≤ ∫ g, F g ∂haar := setIntegral_le_integral hi (ae_of_all _ hn)

theorem core_haar_quartic {w : SU2 → ℝ} (hw : IsCutoff w) :
    ∃ C : ℝ, 0 < C ∧ ∀ x β : ℝ, 1 ≤ x → β ≤ 2*x →
      C * x ^ (-(4:ℝ)) ≤
        ∫ g, (Real.exp (-(β/2) * size g ^ 2) * w g / w 1)^6 ∂haar := by
  obtain ⟨ε,hε,h⟩ := Metric.continuousAt_iff.mp (hw.continuous.continuousAt (x:=1))
    (w 1 / 2) (half_pos hw.one)
  let a := min 1 (ε/2)
  have ha : 0 < a := lt_min zero_lt_one (half_pos hε)
  have ha1 : a ≤ 1 := min_le_left _ _
  have hae : a < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  refine ⟨(a/4)^8 * (Real.exp (-1)/2)^6,by positivity,?_⟩
  intro x β hx hb
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hs : 1 ≤ Real.sqrt x := by simpa using Real.sqrt_le_sqrt hx
  have hex : Continuous (fun g => Real.exp (-(β/2)*size g ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (core_size_continuous.pow 2))
  have hc : Continuous (fun g => (Real.exp (-(β/2)*size g ^ 2) * w g / w 1)^6) :=
    ((hex.mul hw.continuous).div_const (w 1)).pow 6
  refine core_haar_bound (A := (Real.exp (-1)/2)^6) ha ha1 hx (by positivity)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ => by positivity) ?_
  intro g hg
  have hgε : dist g 1 < ε := by
    have hd : dist g 1 = size g := by rw [Subtype.dist_eq,dist_eq_norm]; rfl
    rw [hd]
    exact (hg.trans (div_le_self ha.le hs)).trans_lt hae
  have hwg : w 1 / 2 ≤ w g := by
    have hh := h hgε
    rw [Real.dist_eq,abs_lt] at hh
    linarith only [hh.1,hh.2]
  have hg2 : size g ^ 2 ≤ 1 / x := by
    have hb' := pow_le_pow_left₀ (show 0 ≤ size g from norm_nonneg _)
      (hg.trans (div_le_div_of_nonneg_right ha1 (Real.sqrt_nonneg x))) 2
    rw [div_pow,one_pow,Real.sq_sqrt hx0.le] at hb'
    exact hb'
  have hexp : Real.exp (-1) ≤ Real.exp (-(β/2) * size g ^ 2) := by
    apply Real.exp_le_exp.mpr
    linarith only [(le_div_iff₀ hx0).mp hg2,
      mul_le_mul_of_nonneg_right hb (sq_nonneg (size g))]
  refine pow_le_pow_left₀ (by positivity) ?_ 6
  rw [le_div_iff₀ hw.one,show Real.exp (-1) / 2 * w 1 = Real.exp (-1) * (w 1 / 2) by ring]
  exact mul_le_mul hexp hwg (half_pos hw.one).le (Real.exp_pos _).le

theorem core_haar_lower {w : SU2 → ℝ} (hw : IsCutoff w) :
    ∃ K C : ℝ, 0 < C ∧ ∀ x β : ℝ, 1 ≤ x → 0 ≤ β → β ≤ 2*x →
      C * Real.rpow x (-K) ≤
        ∫ g, (Real.exp (-(β/2) * size g ^ 2) * w g / w 1)^6 ∂haar := by
  obtain ⟨C,hC,h⟩ := core_haar_quartic hw
  exact ⟨4,C,hC,fun x β hx _ hb => h x β hx hb⟩

end Paper.Occupied
end
