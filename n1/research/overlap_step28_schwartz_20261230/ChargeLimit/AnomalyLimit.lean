import ChargeLimit.AnomalyPowers

/-! A nonzero connected form with the two exact powers violates
the running clause, even if the entire sixth-order part vanishes. -/
noncomputable section
open Paper Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace ContDiff
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {i j k l : Fin 4}
variable {C : Form}
open Ordered
variable (W : IsWightman R) (A : Supersymmetry R) (h : conserved R 0 1)

lemma weight_neg (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ((s ^ (-(n:ℝ)) : ℝ):ℂ) = ((s:ℂ)^n)⁻¹ := by
  rw [Real.rpow_neg hs.le,Real.rpow_natCast,Complex.ofReal_inv,Complex.ofReal_pow]

include W A h

lemma sixth_power :
    PowerLimit (vacuumNumber (kin W)) (↑(6:ℕ)) (sixth W) := by
  intro f g
  let F (s : ℝ) := sixth W f g + (s:ℂ)^2 * eighth W f g
  have ht : Tendsto F (𝓝[>] 0) (𝓝 (sixth W f g)) := by
    have hc : Continuous F := by unfold F; fun_prop
    simpa [F] using (hc.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).tendsto
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hp : 0 < s := hs
  have hn : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [magnify,weight_neg _ hp,powers W A h f g hp]
  unfold F
  field_simp

lemma eighth_power (hz : ∀ f g, sixth W f g = 0) :
    PowerLimit (vacuumNumber (kin W)) (↑(8:ℕ)) (eighth W) := by
  intro f g
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hp : 0 < s := hs
  rw [magnify,weight_neg _ hp,powers W A h f g hp,hz,mul_zero,zero_add,
    inv_mul_cancel_left₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hp.ne'))]

lemma no_running : ¬ RunningTwoPoint (vacuumNumber (kin W)) := by
  rw [running_iff]
  rintro ⟨⟨f,g,hfg⟩,hn⟩
  apply hn
  by_cases hz : ∃ f g, sixth W f g ≠ 0
  · exact ⟨_,_,hz,sixth_power W A h⟩
  push Not at hz
  rw [split_connected W f g,hz,zero_add] at hfg
  exact ⟨_,_,⟨f,g,hfg⟩,eighth_power W A h hz⟩

omit h in
theorem nonconservation (hi : Interacting R) : ¬ conserved R 0 1 :=
  fun hc => no_running W A hc (((interacting_iff (kin W)).mp hi).1)

end ChargeLimit.Anomaly
