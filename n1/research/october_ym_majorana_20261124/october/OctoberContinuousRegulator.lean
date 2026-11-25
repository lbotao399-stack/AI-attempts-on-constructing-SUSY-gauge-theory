-- SPDX-License-Identifier: Apache-2.0
import OctoberBareQuadraticSampling
import OctoberAbsoluteIntegral

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Stationary
open YM YM.Lattice YM.RG YM.Precision YM.Wilson YM.Exterior YM.Stationary YM.Stationary.Audience
open YM.WilsonStartup.Design YM.Push.Uniform Filter MeasureTheory
open scoped Topology

/-- The bare Wilson vertices admit the October shell estimates at every positive
    real regulator at most one, uniformly in the choice of diagonal color. -/
theorem wilson_real_regulator {G : Gauge} (hG : G.Simple) {H : Jar G} {σ M : ℝ}
    (hσ : 0 < σ) (fees : H.fees σ M) (grey : H.grey) :
    ∃ B E : ℝ, 0 ≤ B ∧ 0 ≤ E ∧ ∀ (μ : ℝ), 0 < μ → μ ≤ 1 → ∀ i : G.ColorIndex,
      let F := amena μ G H.cast
      |alphaPay i (profitable F) + G.slopeConstant * Real.log μ⁻¹| ≤ B ∧
      ∀ r s : ℝ, μ ≤ r → r < s → s ≤ 1 →
        |cartWeight * (∫ x in orbShell r \ orbShell s, (keelRay F i (exileE x)).re) /
          Real.log (s/r) + G.slopeConstant| ≤ E/(8*Real.pi^2)*(s+(μ/r)^2) := by
  let Z : Jar G := ⟨0,0,0⟩
  have join : Z.combine H = H := by cases H; simp [Z,Jar.combine]
  have zfee : Z.fees σ 0 := by
    refine ⟨fun _ _ => ?_,fun _ _ => ?_,fun _ _ => ?_⟩ <;> change Firm σ 0 (fun _ => (0:ℂ)) <;> simpa using Firm.const hσ (0:ℂ)
  have soft : Z.soft 3 := by
    refine ⟨fun _ _ _ => ?_,fun _ _ _ => ?_,fun _ _ _ => ?_⟩ <;> exact Asymptotics.isBigO_zero _ _
  obtain ⟨a,d,ha,hd,waves⟩ := astronomy fees grey zero_lt_one hσ hG 1 0
  obtain ⟨E,hE,shell⟩ := wilson_shell_slope hG fees grey zero_lt_one hσ 1 0
  refine ⟨cartWeight * costZone a d,E,mul_nonneg cart_weight_pos.le (by unfold costZone; positivity),hE,?_⟩
  intro μ pos small i F
  let η := min σ (μ*(1/128:ℝ))
  have hη : 0 < η := lt_min hσ (by positivity)
  obtain ⟨A,_,bounds⟩ := bound_arbitrary firstClip G (by rfl) 1 zero_lt_one
  have bound := bounds A le_rfl 0 le_rfl
  have floor := fun n => level firstClip (by rfl) n (le_refl 1) (le_refl 1)
  have tk (n : Side) : Ticket H.cast (fineFlare firstClip (top G firstClip) (m:=n)) := by
    have eqn : intended firstClip (top G firstClip) (m:=n) = WilsonQ G n := by
      funext x
      rw [intended,WilsonQ,main_top firstClip _ (by rfl)]
      simp [diff,bulk,firstClip]
    exact Jar.cast_book fees n (eqn ▸ grey n) bound
  have metric : (bed firstClip).metric.strip η 1 := spike_strip 1 1 η (by simp)
  have play := fees.live.mono (min_le_left σ (μ*(1/128:ℝ)))
  have house : HouseWord G (bed firstClip) firstClip 1 1 η 1 μ H.cast :=
    ⟨play,metric,⟨pos,small⟩,min_le_right ..,hη,
      massifTabs play walentes (fun k => tk (walent k)) bound (floor 1)
        (fun k => floor (walent k)) (attached firstClip) (fun _ => top_sworn firstClip (by rfl))
        metric pos small (min_le_right ..) hη,floor,zero_lt_one⟩
  let trial : Orion H σ 1 1 0 := ⟨η,μ,i,bed firstClip,firstClip,Z,join.symm ▸ house,zfee,soft⟩
  obtain ⟨z,K,_,_,strip⟩ := house.done
  obtain ⟨low,high⟩ := waves trial
  simp only [trial,join] at low high
  refine ⟨OctoberRecovery.Stationary.absoluteGeode i strip ha hd pos small low high,?_⟩
  intro r s hr hrs hs
  simpa only [trial,join,F] using shell trial r s hr hrs hs

end OctoberRecovery.Stationary
#print axioms OctoberRecovery.Stationary.wilson_real_regulator
