-- SPDX-License-Identifier: Apache-2.0
import OctoberRadialCore
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Stationary YM.Stationary.Audience Filter MeasureTheory Metric Set
open scoped Topology

/-- The original absolute integral theorem with its exact inner-ball majorant,
    the true outer-domain volume and both endpoints of the annular error. -/
theorem absolute_integral {G : Gauge} {F : Award G} {σ C μ A D : ℝ} (b : G.ColorIndex)
    (strip : ∀ i j, Firm σ C (starTrack (F i j))) (hA : 0 ≤ A)
    (pos : 0 < μ) (small : μ ≤ 1)
    (low : Waves1 A μ (keelRay F b)) (high : Waves2 D μ (keelRay F b) G) :
    |alphaPay b (profitable F) + G.slopeConstant * Real.log μ⁻¹| ≤
      cartWeight*(2*Real.pi^2*(Real.log 2-2/3)*A +
        A/(1+μ)^4*volume.real (boundsEarth \ closedBall (0:Gaia) 1) +
        D*(2*Real.pi^2*(1-μ)+Real.pi^2*(1-μ^2))) := by
  let g (x : Gaia) := (keelRay F b (exileE x)).re
  let L : Set Gaia := closedBall 0 μ
  let B : Set Gaia := closedBall 0 1
  let Q := boundsEarth \ B
  have bin : B ⊆ boundsEarth := fun _ hx => orbs (by simpa [B] using hx)
  have lin : L ⊆ B := closedBall_subset_closedBall small
  have qin : Q ⊆ boundsEarth := Set.sdiff_subset
  have allInt : IntegrableOn g boundsEarth volume := (astute _ (keel_hold b strip)).re
  have bound (x : Gaia) (hx : x ∈ boundsEarth) : ‖g x‖ ≤ A/(‖x‖+μ)^4 :=
    (Real.norm_eq_abs _).trans_le ((Complex.abs_re_le_norm _).trans (low _ (cradleFront _ hx)))
  have inner : ‖∫ x in L,g x‖ ≤ 2*Real.pi^2*(Real.log 2-2/3)*A := by
    have cont : Continuous (fun x : Gaia => A*((‖x‖+μ)^4)⁻¹) :=
      continuous_const.mul (((continuous_norm.add continuous_const).pow 4).inv₀
        (fun x => pow_ne_zero 4 (add_pos_of_nonneg_of_pos (norm_nonneg x) pos).ne'))
    apply (norm_integral_le_of_norm_le (cont.continuousOn.integrableOn_compact (isCompact_closedBall ..)) ?_).trans_eq
    · rw [integral_const_mul,radial_core μ pos,mul_comm]
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_closedBall (x:=(0:Gaia)) (ε:=μ))] with x hx
    exact (bound _ (lin.trans bin hx)).trans_eq (div_eq_mul_inv ..)
  have outer : ‖∫ x in Q,g x‖ ≤ A/(1+μ)^4*volume.real Q := by
    apply norm_setIntegral_le_of_norm_le_const ((measure_mono qin).trans_lt (lt_top_iff_ne_top.2 earth_oaks))
    intro x hx
    have xnorm : 1 ≤ ‖x‖ := le_of_lt (lt_of_not_ge (fun h => hx.2 (by simpa [B] using h)))
    apply (bound x hx.1).trans
    apply div_le_div_of_nonneg_left hA (by positivity)
    gcongr
  have ann := lattice_shell_error (G:=G) (allInt.mono_set (fun _ hx => shell_on hx))
    high pos le_rfl small (le_refl 1)
  have empty : orbShell 1 = ∅ := by ext; simp [orbShell]
  have rate : μ^2*(μ⁻¹^2-1) = 1-μ^2 := by field_simp
  rw [empty,Set.sdiff_empty,one_div,inv_one,one_pow] at ann
  have shell : |cartWeight*(∫ x in orbShell μ,g x)+G.slopeConstant*Real.log μ⁻¹| ≤
      cartWeight*D*(2*Real.pi^2*(1-μ)+Real.pi^2*(1-μ^2)) := by
    apply ann.trans_eq
    rw [mul_assoc (Real.pi^2),rate]
  have inside : (∫ x in B,g x) = (∫ x in orbShell μ,g x)+(∫ x in L,g x) := by
    rw [shell_def,setIntegral_sdiff measurableSet_closedBall (allInt.mono_set bin) lin,sub_add_cancel]
  have outside : (∫ x in Q,g x) = (∫ x in boundsEarth,g x)-(∫ x in B,g x) :=
    setIntegral_sdiff measurableSet_closedBall allInt bin
  rw [polar_clock strip b]
  change |cartWeight*(∫ x in boundsEarth,g x)+_| ≤ _
  rw [show (∫ x in boundsEarth,g x) =
      ((∫ x in L,g x)+(∫ x in Q,g x))+(∫ x in orbShell μ,g x) by rw [outside,inside]; abel,
    mul_add,add_assoc]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos cart_weight_pos]
  have both := (norm_add_le (∫ x in L,g x) (∫ x in Q,g x)).trans (add_le_add inner outer)
  rw [Real.norm_eq_abs] at both
  exact (add_le_add (mul_le_mul_of_nonneg_left both cart_weight_pos.le) shell).trans_eq (by ring)

/-- Projection onto the published statement, with its original normalization
    and assumptions. This proof uses the preceding three-region estimate. -/
theorem absoluteGeode {G : Gauge} {σ μ C D : ℝ} {F : Award G} (b : G.ColorIndex)
    (strip : ∀ i j, Firm σ C (starTrack (F i j))) {A : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (pos : 0 < μ) (small : μ ≤ 1) (low : Waves1 A μ (keelRay F b))
    (high : Waves2 D μ (keelRay F b) G) :
    |alphaPay b (profitable F)+G.slopeConstant*Real.log μ⁻¹| ≤ cartWeight*costZone A D := by
  apply (absolute_integral b strip hA pos small low high).trans
  apply mul_le_mul_of_nonneg_left _ cart_weight_pos.le
  unfold costZone
  apply add_le_add
  · apply add_le_add
    · rw [mul_comm A]
      apply mul_le_mul_of_nonneg_right _ hA
      nlinarith only [mul_nonneg (sq_nonneg Real.pi)
        (show 0 ≤ 11/12-Real.log 2 by linarith only [Real.log_two_lt_d9])]
    · exact mul_le_mul (div_le_self hA (one_le_pow₀ (by linarith) : 1 ≤ (1+μ)^4))
        (measureReal_mono Set.sdiff_subset earth_oaks) (by positivity) hA
  apply mul_le_mul_of_nonneg_left _ hD
  exact add_le_add (mul_le_of_le_one_right (by positivity) (by linarith))
    (mul_le_of_le_one_right (by positivity) (by nlinarith [sq_nonneg μ]))

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.absolute_integral
#print axioms OctoberRecovery.Stationary.absoluteGeode
