-- SPDX-License-Identifier: Apache-2.0
import OctoberHaarLaplace
import YM.Next.RANK.Axial

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Rank
open YM YM.Wilson YM.Lattice MeasureTheory Set

/-- The fundamental Wilson face at stiffness t⁻², between its small Haar ball
    and its linear chord cost. The radius and the Haar measure are the submitted ones. -/
theorem wilson_face_sandwich (G : Gauge) {t : ℝ} (ht : 0<t) :
    Real.exp (-(1:ℝ)/2)*G.probHaar.real (G.shell t) ≤
      (∫ u,Real.exp (-(G.price u/t^2)) ∂G.probHaar) ∧
    (∫ u,Real.exp (-(G.price u/t^2)) ∂G.probHaar) ≤
      Real.exp ((1:ℝ)/2)*(∫ u,Real.exp (-(G.chord u/t)) ∂G.probHaar) := by
  let F (u : G.El) := Real.exp (-(G.price u/t^2))
  have hi : Integrable F G.probHaar := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    unfold F; fun_prop
  have identity (u : G.El) : G.price u/t^2=(G.chord u/t)^2/2 := by
    rw [div_pow,G.chord_price]; ring
  constructor
  · calc
      _ = ∫ u,(G.shell t).indicator (fun _ : G.El => Real.exp (-(1:ℝ)/2)) u ∂G.probHaar := by
        rw [integral_indicator (G.shell_meas _),setIntegral_const,smul_eq_mul,mul_comm]
      _ ≤ _ := by
        apply integral_mono ((integrable_const _).indicator (G.shell_meas _)) hi
        intro u
        by_cases mem : u ∈ G.shell t
        · rw [indicator_of_mem mem]
          apply Real.exp_monotone
          rw [identity]
          have le : G.chord u/t≤1 := (div_le_one ht).mpr mem
          have nonneg := div_nonneg (G.chord_nonneg u) ht.le
          nlinarith only [mul_nonneg (sub_nonneg.mpr le) (add_nonneg zero_le_one nonneg)]
        · rw [indicator_of_notMem mem]
          exact (Real.exp_pos _).le
  · rw [← integral_const_mul]
    apply integral_mono hi
    · apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      fun_prop
    intro u
    change Real.exp (-(G.price u/t^2)) ≤ Real.exp ((1:ℝ)/2)*Real.exp (-(G.chord u/t))
    rw [← Real.exp_add]
    apply Real.exp_monotone
    rw [identity]
    nlinarith only [sq_nonneg (G.chord u/t-1)]

/-- Two fixed constants give the exact weak-coupling power in every compact
    matrix gauge group in the submission, including real dimension zero. -/
theorem wilson_face_power (G : Gauge) : ∃ a b : ℝ, 0<a ∧ 0<b ∧ ∀ t : ℝ, 0<t → t≤1 →
    a*t^G.lieDim ≤ (∫ u,Real.exp (-(G.price u/t^2)) ∂G.probHaar) ∧
    (∫ u,Real.exp (-(G.price u/t^2)) ∂G.probHaar) ≤ b*t^G.lieDim := by
  obtain ⟨a,b,ha,hb,balls⟩ := YM.Next.Rank.shell_volume G
  refine ⟨Real.exp (-(1:ℝ)/2)*a,Real.exp ((1:ℝ)/2)*(b*G.lieDim.factorial),
    mul_pos (Real.exp_pos _) ha, ?_, ?_⟩
  · positivity
  intro t ht small
  obtain ⟨lo,hi⟩ := wilson_face_sandwich G ht
  constructor
  · rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((balls t ht).1 small) (Real.exp_pos _).le).trans lo
  · rw [mul_assoc]
    exact hi.trans (mul_le_mul_of_nonneg_left
      (chord_factorial G ht fun r hr => (balls r hr).2) (Real.exp_pos _).le)

/-- Push the Wilson weight through the submitted chord distribution. -/
theorem wilson_face_layer (G : Gauge) {t : ℝ} (ht : 0<t) :
    (∫ u,Real.exp (-(t*G.price u)) ∂G.probHaar) =
    ∫ y in Ioi (0:ℝ),G.probHaar.real (G.shell (Real.sqrt (2*y/t)))*Real.exp (-y) := by
  classical
  let E : Set (G.El × ℝ) := {p | t*G.price p.1 ≤ p.2}
  let F := E.indicator (fun p : G.El × ℝ => Real.exp (-p.2))
  let ν := volume.restrict (Ici (0:ℝ))
  have measurable : MeasurableSet E := by apply isClosed_le _ _ |>.measurableSet <;> fun_prop
  have radial : Integrable (fun y : ℝ => Real.exp (-y)) ν :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_neg_Ioi 0)
  have product : Integrable F (G.probHaar.prod ν) := (radial.comp_snd G.probHaar).indicator measurable
  have time (u : G.El) : (∫ y,F (u,y) ∂ν)=Real.exp (-(t*G.price u)) := by
    have i : (fun y => F (u,y))=(Ici (t*G.price u)).indicator (fun y : ℝ => Real.exp (-y)) := rfl
    rw [i,show ν=volume.restrict (Ici (0:ℝ)) from rfl,setIntegral_indicator measurableSet_Ici,
      inter_eq_right.mpr (Ici_subset_Ici.mpr (mul_nonneg ht.le (G.price_range u).1)),
      integral_Ici_eq_integral_Ioi,integral_exp_neg_Ioi]
  have color (y : ℝ) (hy : 0≤y) :
      (∫ u,F (u,y) ∂G.probHaar)=G.probHaar.real (G.shell (Real.sqrt (2*y/t)))*Real.exp (-y) := by
    have sets : {u | t*G.price u≤y}=G.shell (Real.sqrt (2*y/t)) := by
      ext u
      change t*G.price u≤y ↔ G.chord u≤_
      rw [Real.le_sqrt (G.chord_nonneg _) (by positivity),G.chord_price,le_div_iff₀ ht]
      constructor <;> intro h <;> nlinarith only [h]
    have i : (fun u => F (u,y))=({u | t*G.price u≤y}:Set G.El).indicator (fun _ => Real.exp (-y)) := rfl
    rw [i,sets,integral_indicator (G.shell_meas _),setIntegral_const,smul_eq_mul]
  calc
    _ = ∫ u,∫ y,F (u,y) ∂ν ∂G.probHaar := by simp_rw [time]
    _ = ∫ y,∫ u,F (u,y) ∂G.probHaar ∂ν := integral_integral_swap product
    _ = _ := by
      rw [show ν=volume.restrict (Ici (0:ℝ)) from rfl,integral_Ici_eq_integral_Ioi]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      exact color y hy.le

theorem wilson_face_gamma (G : Gauge) {t b : ℝ} (ht : 0<t)
    (balls : ∀ r : ℝ,0<r → G.probHaar.real (G.shell r)≤b*r^G.lieDim) :
    (∫ u,Real.exp (-(t*G.price u)) ∂G.probHaar) ≤
    b*(Real.sqrt (2/t))^G.lieDim*Real.Gamma ((G.lieDim:ℝ)/2+1) := by
  let d := (G.lieDim:ℝ)/2
  have hd : 0<d+1 := by dsimp [d]; positivity
  have integrable : IntegrableOn (fun y : ℝ => Real.exp (-y)*y^d) (Ioi 0) := by
    simpa only [add_sub_cancel_right] using Real.GammaIntegral_convergent hd
  have shellmeas : Measurable (fun y : ℝ => G.probHaar.real (G.shell (Real.sqrt (2*y/t)))) := by
    apply Monotone.measurable
    intro x y h
    exact measureReal_mono (fun u hu => hu.trans (Real.sqrt_le_sqrt (by gcongr)))
  have integrableShell : IntegrableOn (fun y : ℝ =>
        G.probHaar.real (G.shell (Real.sqrt (2*y/t)))*Real.exp (-y)) (Ioi 0) := by
    apply (integrableOn_exp_neg_Ioi 0).mono' (shellmeas.mul (by fun_prop)).aestronglyMeasurable
    filter_upwards with y
    change ‖G.probHaar.real (G.shell (Real.sqrt (2*y/t)))*Real.exp (-y)‖ ≤ Real.exp (-y)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg measureReal_nonneg (Real.exp_pos _).le)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le ((measureReal_mono (subset_univ _)).trans_eq (by simp))
  rw [wilson_face_layer G ht]
  calc
    _ ≤ ∫ y : ℝ in Ioi 0,(b*Real.sqrt (2/t)^G.lieDim)*(Real.exp (-y)*y^d) := by
      apply integral_mono_ae integrableShell (integrable.const_mul _)
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
      have hy' : 0<y := hy
      have h := mul_le_mul_of_nonneg_right (balls (Real.sqrt (2*y/t)) (by positivity)) (Real.exp_pos (-y)).le
      apply h.trans_eq
      rw [show 2*y/t=(2/t)*y by ring,Real.sqrt_mul (by positivity),mul_pow]
      have half : (Real.sqrt y)^G.lieDim=y^d := by
        rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul hy'.le]
        congr 1
        dsimp [d]; ring
      rw [half]; ring
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      simpa only [add_sub_cancel_right] using (Real.Gamma_eq_integral hd).symm

end OctoberRecovery.Rank
#print axioms OctoberRecovery.Rank.wilson_face_sandwich
#print axioms OctoberRecovery.Rank.wilson_face_power
#print axioms OctoberRecovery.Rank.wilson_face_layer
#print axioms OctoberRecovery.Rank.wilson_face_gamma
