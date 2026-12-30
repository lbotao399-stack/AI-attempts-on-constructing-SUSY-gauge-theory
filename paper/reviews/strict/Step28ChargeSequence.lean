import Paper.Target
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.WithLp

namespace Paper
open Filter MeasureTheory Set Function
open scoped Topology ContDiff SchwartzMap
noncomputable section
set_option simprocs false

private def bump1 : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩

def actualChargeTime : ℝ → ℝ := bump1.normed volume

def actualChargeSpace (x : Fin 3 → ℝ) : ℝ := ∏ i, bump1 (x i)

private theorem chargeSpace_bounds {x : Fin 3 → ℝ} (hx : actualChargeSpace x ≠ 0)
    (i : Fin 3) : ‖x i‖ < 2 := by
  have hn : bump1 (x i) ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hx) i (Finset.mem_univ i)
  have hm : x i ∈ Function.support bump1 := hn
  rw [bump1.support_eq, Metric.mem_ball,dist_zero_right] at hm
  exact hm

private theorem chargeSpace_compact : HasCompactSupport actualChargeSpace := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Fin 3 → ℝ) 2)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    fun i => (chargeSpace_bounds hx i).le

private theorem chargeSpace_near : ∀ᶠ y in 𝓝 (0:Fin 3→ℝ), actualChargeSpace y = 1 := by
  have h (i : Fin 3) : ∀ᶠ y in 𝓝 (0:Fin 3→ℝ), bump1 (y i) = 1 := by
    have e : Tendsto (fun y : Fin 3→ℝ => y i) (𝓝 0) (𝓝 0) := by
      simpa using ((continuous_apply i).continuousAt (x := (0:Fin 3→ℝ))).tendsto
    exact e.eventually bump1.eventuallyEq_one
  filter_upwards [eventually_all.mpr h] with y hy
  simp [actualChargeSpace,hy]

def actualChargeRaw (R : ℕ) (x : Space) : ℂ :=
  ((actualChargeTime (x 3) * actualChargeSpace (fun i => x i.castSucc / ((R:ℝ)+1)) : ℝ) : ℂ)

private theorem chargeRaw_smooth (R : ℕ) : ContDiff ℝ ∞ (actualChargeRaw R) := by
  have ht : ContDiff ℝ ∞ (fun x : Space => actualChargeTime (x 3)) :=
    bump1.contDiff_normed.comp (contDiff_piLp_apply 2)
  have hb : ContDiff ℝ ∞ (fun x : Space => actualChargeSpace (fun i => x i.castSucc / ((R:ℝ)+1))) := by
    unfold actualChargeSpace
    apply contDiff_prod
    intro i _
    exact bump1.contDiff.comp ((contDiff_piLp_apply 2).div_const _)
  exact Complex.ofRealCLM.contDiff.comp (ht.mul hb)

private theorem chargeRaw_compact (R : ℕ) : HasCompactSupport (actualChargeRaw R) := by
  let B : ℝ := 2*((R:ℝ)+1)
  let K : Set (Fin 4 → ℝ) := Set.univ.pi (fun _ => Metric.closedBall (0:ℝ) B)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  apply HasCompactSupport.of_support_subset_isCompact
    (hK.image (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)))
  intro x hx
  have ht : actualChargeTime (x 3) ≠ 0 := by
    intro h
    exact hx (by simp [actualChargeRaw,h])
  have hb : actualChargeSpace (fun i => x i.castSucc / ((R:ℝ)+1)) ≠ 0 := by
    intro h
    exact hx (by simp [actualChargeRaw,h])
  use x.ofLp
  refine ⟨?_,rfl⟩
  intro i _
  rw [Metric.mem_closedBall,dist_zero_right]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hmem : x 3 ∈ Function.support (bump1.normed volume) := ht
    rw [bump1.support_normed_eq,Metric.mem_ball,dist_zero_right] at hmem
    change ‖x 3‖ < 2 at hmem
    have hr : 0 ≤ (R:ℝ) := Nat.cast_nonneg R
    change ‖x 3‖ ≤ B
    exact hmem.le.trans (by dsimp [B]; linarith)
  · have h := chargeSpace_bounds hb j
    have hp : 0 < (R:ℝ)+1 := by positivity
    simp only [norm_div,Real.norm_eq_abs,abs_of_pos hp] at h
    change ‖x j.castSucc‖ ≤ B
    exact ((div_lt_iff₀ hp).mp h).le

/-- A genuine nonempty author charge-profile family: normalized compact
smooth time bump, spatial product bump equal to one near zero, and
the literal R+1 dilation. -/
theorem actual_charge_sequence_exists : ∃ a : ℕ → 𝓢(Space,ℂ), IsChargeSequence a := by
  let a := fun R => (chargeRaw_compact R).toSchwartzMap (chargeRaw_smooth R)
  refine ⟨a,actualChargeTime,actualChargeSpace,bump1.hasCompactSupport_normed,
    bump1.integral_normed,chargeSpace_near,chargeSpace_compact,?_⟩
  intro R x
  change actualChargeRaw R x = _
  unfold actualChargeRaw
  push_cast
  rfl

end
end Paper
#print axioms Paper.actual_charge_sequence_exists
