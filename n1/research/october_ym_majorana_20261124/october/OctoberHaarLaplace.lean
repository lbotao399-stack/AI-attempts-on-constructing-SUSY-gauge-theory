-- SPDX-License-Identifier: Apache-2.0
import YM.Next.RANK.Haar
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Rank
open YM MeasureTheory Set Function
open scoped Topology

/-- Integrating the exponential chord cost first in the radial variable expresses
    its Haar integral exactly in terms of the original closed chord balls. -/
theorem chord_layer (G : Gauge) {t : ℝ} (ht : 0<t) :
    (∫ u, Real.exp (-(G.chord u/t)) ∂G.probHaar) =
    ∫ y in Ioi (0:ℝ), G.probHaar.real (G.shell (y*t))*Real.exp (-y) := by
  classical
  let E : Set (G.El × ℝ) := {p | G.chord p.1 ≤ p.2*t}
  let F := E.indicator (fun p : G.El × ℝ => Real.exp (-p.2))
  let ν := volume.restrict (Ici (0:ℝ))
  have measurable : MeasurableSet E := by
    apply isClosed_le _ _ |>.measurableSet <;> fun_prop
  have radial : Integrable (fun y : ℝ => Real.exp (-y)) ν :=
    Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi (integrableOn_exp_neg_Ioi 0)
  have product : Integrable F (G.probHaar.prod ν) := (radial.comp_snd G.probHaar).indicator measurable
  have time (u : G.El) : (∫ y, F (u,y) ∂ν) = Real.exp (-(G.chord u/t)) := by
    have idfun : (fun y => F (u,y)) = (Ici (G.chord u/t)).indicator (fun y : ℝ => Real.exp (-y)) := by
      funext y
      simp only [F,E,indicator,mem_setOf_eq,mem_Ici,div_le_iff₀ ht]
    rw [idfun,show ν=volume.restrict (Ici (0:ℝ)) from rfl,setIntegral_indicator measurableSet_Ici,
      inter_eq_right.mpr (Ici_subset_Ici.mpr (div_nonneg (G.chord_nonneg u) ht.le)),
      integral_Ici_eq_integral_Ioi,integral_exp_neg_Ioi]
  have color (y : ℝ) : (∫ u, F (u,y) ∂G.probHaar) = G.probHaar.real (G.shell (y*t))*Real.exp (-y) := by
    have idfun : (fun u => F (u,y)) = (G.shell (y*t)).indicator (fun _ => Real.exp (-y)) := by
      funext u
      rfl
    rw [idfun,integral_indicator (G.shell_meas _),setIntegral_const,smul_eq_mul]
  calc
    _ = ∫ u, ∫ y, F (u,y) ∂ν ∂G.probHaar := by simp_rw [time]
    _ = ∫ y, ∫ u, F (u,y) ∂G.probHaar ∂ν := integral_integral_swap product
    _ = _ := by simp only [color,ν,integral_Ici_eq_integral_Ioi]

/-- A ball bound with constant b yields a chord cost with constant b d!. -/
theorem chord_factorial (G : Gauge) {t b : ℝ} (ht : 0<t)
    (balls : ∀ r : ℝ, 0<r → G.probHaar.real (G.shell r) ≤ b*r^G.lieDim) :
    (∫ u, Real.exp (-(G.chord u/t)) ∂G.probHaar) ≤
      (b*(G.lieDim.factorial:ℝ))*t^G.lieDim := by
  let d := G.lieDim
  have positive : 0<(d:ℝ)+1 := by positivity
  have gamma : IntegrableOn (fun y : ℝ => Real.exp (-y)*y^d) (Ioi 0) := by
    simpa only [add_sub_cancel_right,Real.rpow_natCast] using Real.GammaIntegral_convergent positive
  have value : (∫ y : ℝ in Ioi 0, Real.exp (-y)*y^d) = d.factorial := by
    simpa only [add_sub_cancel_right,Real.rpow_natCast,Real.Gamma_nat_eq_factorial] using
      (Real.Gamma_eq_integral positive).symm
  have shellmeas : Measurable (fun y : ℝ => G.probHaar.real (G.shell (y*t))) := by
    apply Monotone.measurable
    intro x y h
    exact measureReal_mono (fun u hu => hu.trans (mul_le_mul_of_nonneg_right h ht.le))
  have integ : IntegrableOn (fun y : ℝ => G.probHaar.real (G.shell (y*t))*Real.exp (-y)) (Ioi 0) := by
    apply (integrableOn_exp_neg_Ioi 0).mono' (shellmeas.mul (by fun_prop)).aestronglyMeasurable
    filter_upwards with y
    change ‖G.probHaar.real (G.shell (y*t))*Real.exp (-y)‖ ≤ Real.exp (-y)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg measureReal_nonneg (Real.exp_pos _).le)]
    apply mul_le_of_le_one_left (Real.exp_pos _).le
    exact (measureReal_mono (subset_univ _)).trans_eq (by simp)
  rw [chord_layer G ht]
  calc
    _ ≤ ∫ y : ℝ in Ioi 0, (b*t^d)*(Real.exp (-y)*y^d) := by
      apply integral_mono_ae integ (gamma.const_mul _)
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
      have bound := mul_le_mul_of_nonneg_right (balls (y*t) (mul_pos hy ht)) (Real.exp_pos (-y)).le
      change _ ≤ b*(y*t)^d*Real.exp (-y) at bound
      exact bound.trans_eq (by rw [mul_pow]; ring)
    _ = _ := by rw [integral_const_mul,value]; ring

/-- Reconstruct the submitted Haar input with the original statement. -/
theorem integral_budget (G : Gauge) : ∃ a b : ℝ, 0<a ∧ a≤1 ∧ 1≤b ∧
    (∀ r : ℝ, 0<r → r≤1 → a*r^G.lieDim ≤ G.probHaar.real (G.shell (r/4))) ∧
    (∀ t : ℝ, 0<t → (∫ u, Real.exp (-(G.chord u/t)) ∂G.probHaar) ≤ b*t^G.lieDim) := by
  obtain ⟨a,b,ha,_,balls⟩ := YM.Next.Rank.shell_volume G
  refine ⟨min (a/4^G.lieDim) 1, max 1 (b*G.lieDim.factorial), lt_min (by positivity) zero_lt_one,
    min_le_right ..,le_max_left ..,?_,?_⟩
  · intro r hr small
    calc
      _ ≤ a/4^G.lieDim*r^G.lieDim := mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)
      _ = a*(r/4)^G.lieDim := by rw [div_pow]; ring
      _ ≤ _ := (balls _ (by positivity)).1 (by linarith)
  · intro t ht
    exact (chord_factorial G ht (fun r hr => (balls r hr).2)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

end OctoberRecovery.Rank
#print axioms OctoberRecovery.Rank.chord_layer
#print axioms OctoberRecovery.Rank.chord_factorial
#print axioms OctoberRecovery.Rank.integral_budget
