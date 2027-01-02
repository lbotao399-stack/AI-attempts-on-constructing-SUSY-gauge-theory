import Paper.Target
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! # Normalized compact profiles for the physical supercurrent

Time is coordinate 3. The dilation acts on coordinates 0, 1, 2 only,
with exactly the factor R+1 of Paper.IsChargeSequence.
-/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Paper
open Filter MeasureTheory Set
open scoped Topology ContDiff SchwartzMap
noncomputable section

def chargeProfile (t : ℝ → ℝ) (b : (Fin 3 → ℝ) → ℝ) (R : ℕ) (x : Space) : ℂ :=
  (t (x 3) : ℂ) * b (fun i => x i.castSucc / ((R:ℝ)+1))

private theorem charge_spatial_smooth (R : ℕ) :
    ContDiff ℝ ∞ (fun x : Space => fun i : Fin 3 => x i.castSucc / ((R:ℝ)+1)) :=
  contDiff_pi.mpr fun i =>
    (EuclideanSpace.proj i.castSucc : Space →L[ℝ] ℝ).contDiff.div_const _

theorem chargeProfile_smooth {t : ℝ → ℝ} {b : (Fin 3 → ℝ) → ℝ}
    (ht : ContDiff ℝ ∞ t) (hb : ContDiff ℝ ∞ b) (R : ℕ) :
    ContDiff ℝ ∞ (chargeProfile t b R) :=
  (Complex.ofRealCLM.contDiff.comp (ht.comp
    (EuclideanSpace.proj 3 : Space →L[ℝ] ℝ).contDiff)).mul
      (Complex.ofRealCLM.contDiff.comp (hb.comp (charge_spatial_smooth R)))

theorem chargeProfile_support {t : ℝ → ℝ} {b : (Fin 3 → ℝ) → ℝ} {A B : ℝ}
    (ht : ∀ τ ∈ tsupport t, |τ| ≤ A) (hb : ∀ y ∈ tsupport b, ‖y‖ ≤ B) (R : ℕ) :
    tsupport (chargeProfile t b R) ⊆
      {x : Space | |x 3| ≤ A ∧ ∀ i : Fin 3, |x i.castSucc| ≤ B * ((R:ℝ)+1)} := by
  have hclosed : IsClosed
      {x : Space | |x 3| ≤ A ∧ ∀ i : Fin 3, |x i.castSucc| ≤ B * ((R:ℝ)+1)} := by
    rw [Set.setOf_and,Set.setOf_forall]
    exact (isClosed_le (EuclideanSpace.proj 3 : Space →L[ℝ] ℝ).continuous.abs
      continuous_const).inter (isClosed_iInter fun i =>
        isClosed_le (EuclideanSpace.proj i.castSucc : Space →L[ℝ] ℝ).continuous.abs continuous_const)
  refine closure_minimal (fun x hx => ?_) hclosed
  let y : Fin 3 → ℝ := fun i => x i.castSucc / ((R:ℝ)+1)
  have ht' : t (x 3) ≠ 0 := by
    intro h
    exact hx (by simp [chargeProfile,h])
  have hb' : b y ≠ 0 := by
    intro h
    change (t (x 3) : ℂ) * (b y : ℂ) ≠ 0 at hx
    exact hx (by rw [h,Complex.ofReal_zero,mul_zero])
  refine ⟨ht _ (subset_tsupport t ht'),fun i => ?_⟩
  have hi := (norm_le_pi_norm y i).trans (hb _ (subset_tsupport b hb'))
  have hp : 0 < (R:ℝ)+1 := by positivity
  rwa [Real.norm_eq_abs,show y i = _ from rfl,abs_div,abs_of_pos hp,div_le_iff₀ hp] at hi

private theorem chargeProfile_compact {t : ℝ → ℝ} {b : (Fin 3 → ℝ) → ℝ}
    (ht : HasCompactSupport t) (hb : HasCompactSupport b) (R : ℕ) :
    HasCompactSupport (chargeProfile t b R) := by
  obtain ⟨A,hA⟩ := ht.exists_bound_of_continuousOn (f:=id) continuousOn_id
  obtain ⟨B,hB⟩ := hb.exists_bound_of_continuousOn (f:=id) continuousOn_id
  let M := max A (B * ((R:ℝ)+1))
  have hc := (isCompact_Icc (a:=fun _ : Fin 4 => -M) (b:=fun _ => M)).image
    (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ))
  refine hc.of_isClosed_subset (isClosed_tsupport _) (fun x hx => ?_)
  have h := chargeProfile_support (t:=t) (b:=b) (A:=A) (B:=B) hA hB R hx
  have hx' (i : Fin 4) : |x i| ≤ M := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact h.1.trans (le_max_left _ _)
    · exact (h.2 j).trans (le_max_right _ _)
  exact ⟨x.ofLp,⟨fun i => (abs_le.mp (hx' i)).1,fun i => (abs_le.mp (hx' i)).2⟩,rfl⟩

/-- Any smooth compact pair of profiles gives Schwartz tests. -/
def chargeSequenceOf {t : ℝ → ℝ} {b : (Fin 3 → ℝ) → ℝ}
    (ht : HasCompactSupport t) (hb : HasCompactSupport b)
    (hdt : ContDiff ℝ ∞ t) (hdb : ContDiff ℝ ∞ b) (R : ℕ) : 𝓢(Space,ℂ) :=
  (chargeProfile_compact ht hb R).toSchwartzMap (chargeProfile_smooth hdt hdb R)

theorem isChargeSequence_of {t : ℝ → ℝ} {b : (Fin 3 → ℝ) → ℝ}
    (ht : HasCompactSupport t) (hb : HasCompactSupport b)
    (hdt : ContDiff ℝ ∞ t) (hdb : ContDiff ℝ ∞ b)
    (ht1 : ∫ τ, t τ = 1) (hb1 : ∀ᶠ y in 𝓝 0, b y = 1) :
    IsChargeSequence (chargeSequenceOf ht hb hdt hdb) :=
  ⟨t,b,ht,ht1,hb1,hb,fun _ _ => rfl⟩

def chargeTimeBump : ContDiffBump (0:ℝ) := ⟨1,2,zero_lt_one,one_lt_two⟩
def chargeSpatialBump : ContDiffBump (0:Fin 3 → ℝ) := ⟨1,2,zero_lt_one,one_lt_two⟩

/-- Time integral one and spatial plateau on the unit ball in the supremum norm. -/
def chargeSequence : ℕ → 𝓢(Space,ℂ) :=
  chargeSequenceOf (chargeTimeBump.hasCompactSupport_normed (μ:=volume))
    chargeSpatialBump.hasCompactSupport chargeTimeBump.contDiff_normed chargeSpatialBump.contDiff

theorem chargeSequence_apply (R : ℕ) (x : Space) :
    chargeSequence R x = (chargeTimeBump.normed volume (x 3) : ℂ) *
      chargeSpatialBump (fun i : Fin 3 => x i.castSucc / ((R:ℝ)+1)) := rfl

theorem chargeSequence_isChargeSequence : IsChargeSequence chargeSequence :=
  isChargeSequence_of _ _ _ _ chargeTimeBump.integral_normed chargeSpatialBump.eventuallyEq_one

theorem exists_chargeSequence : ∃ h, IsChargeSequence h :=
  ⟨chargeSequence,chargeSequence_isChargeSequence⟩

theorem chargeSequence_support (R : ℕ) :
    tsupport (chargeSequence R) ⊆
      {x : Space | |x 3| ≤ 2 ∧ ∀ i : Fin 3, |x i.castSucc| ≤ 2 * ((R:ℝ)+1)} := by
  apply chargeProfile_support (t:=chargeTimeBump.normed volume) (b:=⇑chargeSpatialBump) _ _ R
  · intro τ hτ
    rw [chargeTimeBump.tsupport_normed_eq,Metric.mem_closedBall,dist_zero_right] at hτ
    exact hτ
  · intro y hy
    rw [chargeSpatialBump.tsupport_eq,Metric.mem_closedBall,dist_zero_right] at hy
    exact hy

theorem chargeSequence_plateau (R : ℕ) (x : Space)
    (hx : ∀ i : Fin 3, |x i.castSucc| ≤ (R:ℝ)+1) :
    chargeSequence R x = (chargeTimeBump.normed volume (x 3) : ℂ) := by
  have hp : 0 < (R:ℝ)+1 := by positivity
  rw [chargeSequence_apply,chargeSpatialBump.one_of_mem_closedBall,Complex.ofReal_one,mul_one]
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg chargeSpatialBump.rIn_pos.le]
  intro i
  change ‖x i.castSucc / ((R:ℝ)+1)‖ ≤ (1:ℝ)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos hp,div_le_iff₀ hp,one_mul]
  exact hx i

end
end Paper
