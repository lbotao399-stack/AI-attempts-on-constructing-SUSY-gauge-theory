-- SPDX-License-Identifier: Apache-2.0
import OctoberWilsonFaceResponse
import YM.Gauge.Lie

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Lattice YM.Wilson MeasureTheory ProbabilityTheory NormedSpace
open scoped Matrix.Norms.Frobenius

private theorem tangent_commutes {G : Gauge} (X M : G.Mat)
    (h : ∀ t : ℝ, exp (t • X)*M = M*exp (t • X)) : X*M = M*X := by
  have d : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
    simpa using! hasDerivAt_exp_smul_const X (0 : ℝ)
  have l := d.mul_const M
  have r := d.const_mul M
  rw [show (fun t : ℝ => exp (t • X)*M) = (fun t : ℝ => M*exp (t • X)) from funext h] at l
  exact l.unique r

private theorem noncommuting_links {G : Gauge} (hG : G.Simple) :
    ∃ u v : G.El, u*v ≠ v*u := by
  by_contra! all
  obtain ⟨X,hX,Y,hY,bracket⟩ := hG.1
  apply bracket
  apply sub_eq_zero.mpr
  apply tangent_commutes X Y
  intro t
  apply Eq.symm
  apply tangent_commutes Y _
  intro s
  obtain ⟨u,hu⟩ := (G.mem_lie.mp hX) t
  obtain ⟨v,hv⟩ := (G.mem_lie.mp hY) s
  rw [← hu,← hv,← G.mat_mul,← G.mat_mul,all]

private theorem positive_energy_config {G : Gauge} (hG : G.Simple) (n : Side) :
    ∃ U : Config G n, 0 < energy U := by
  classical
  obtain ⟨u,v,noncomm⟩ := noncommuting_links hG
  let U : Config G n := fun e => if e.2=0 then u else if e.2=1 then v else 1
  let p : Face (Per n) := ⟨0,⟨(0,1),by decide⟩⟩
  have face : faceValue U p = u*(v*(u⁻¹*v⁻¹)) := by
    simp [U,p,faceValue,square,travel]
  have diff : faceValue U p ≠ 1 := by
    intro h
    rw [face] at h
    apply noncomm
    calc
      u*v = (u*(v*(u⁻¹*v⁻¹)))*(v*u) := by group
      _ = v*u := by rw [h,one_mul]
  have mat : G.mat (faceValue U p) ≠ 1 :=
    fun h => diff (G.mat_injective (h.trans G.mat_one.symm))
  have chord : 0 < G.chord (faceValue U p) := by
    apply div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr mat))
    exact Real.sqrt_pos.mpr (by exact_mod_cast G.dimPos)
  have price : 0 < G.price (faceValue U p) := by
    nlinarith [G.chord_price (faceValue U p),sq_pos_of_pos chord]
  exact ⟨U,Finset.sum_pos' (fun q _ => (G.price_range (faceValue U q)).1)
    ⟨p,Finset.mem_univ _,price⟩⟩

/-- For every simple source group, even the one-site torus supports a flat
    configuration and a positive-energy commutator. Product Haar has full
    support, and is absolutely continuous with respect to each Wilson law. -/
theorem wilson_energy_variance_pos {G : Gauge} (hG : G.Simple) (n : Side) (β : ℝ) :
    0 < variance energy (law G n β) := by
  by_contra! h
  have zero := le_antisymm h (variance_nonneg _ _)
  have ae := ae_eq_integral_of_variance_eq_zero
    (energy_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) zero
  have ac : prior G n ≪ law G n β := by
    rw [wilson_law_as_energy_tilt]
    apply absolutelyContinuous_tilted
    simp_rw [show ∀ U : Config G n, β*(-energy U) = -β*energy U from fun _ => by ring]
    exact bare_integrable β
  haveI : (prior G n).IsOpenPosMeasure := by unfold prior; infer_instance
  have constant : (energy : Config G n → ℝ) = fun _ => ∫ U, energy U ∂law G n β :=
    Measure.eq_of_ae_eq (ac.ae_le ae) energy_cont continuous_const
  have flat : energy (fun _ => (1:G.El) : Config G n) = 0 := by
    simp [energy,faceValue,square,travel]
  obtain ⟨U,hU⟩ := positive_energy_config hG n
  have e := (congrFun constant U).trans (congrFun constant (fun _ => 1)).symm
  exact hU.ne' (e.trans flat)

theorem wilson_mean_energy_strictAnti {G : Gauge} (hG : G.Simple) (n : Side) :
    StrictAnti (fun β => ∫ U, energy U ∂law G n β) :=
  strictAnti_of_hasDerivAt_neg (fun β => (wilson_energy_response G n β).2)
    (fun β => neg_neg_of_pos (wilson_energy_variance_pos hG n β))

end OctoberRecovery
#print axioms OctoberRecovery.wilson_energy_variance_pos
#print axioms OctoberRecovery.wilson_mean_energy_strictAnti
