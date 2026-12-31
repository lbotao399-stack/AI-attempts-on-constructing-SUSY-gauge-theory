import ChargeLimit.EuclideanScaling
import ChargeLimit.MomentCluster

/-! Translate a negative-time bump further into the past.
On a neighborhood of the closed energy cone this is multiplication
by a rescaled Schwartz function of frequency, even at the apex. -/
noncomputable section
open Paper Filter MeasureTheory FourierTransform Complex
open scoped Topology Real FourierTransform
namespace ChargeLimit.Tubes
open Physical Ordered Spectral
variable {g : Test} {n : ℕ}

def retreat (g : Test) (n : ℕ) : Test := advance (-(node n)⁻¹) g

lemma Before.retreat (h : Before g) (n : ℕ) : Before (retreat g n) := by
  refine ⟨advance_compact _ h.compact,fun x hx => ?_⟩
  have he := h.time _ (advance_support (t:=-(node n)⁻¹) hx)
  rw [PiLp.sub_apply,tick_time] at he
  linarith [inv_pos.mpr (node_pos n)]

def remoteWave : Test := dampedWave (tick (-1))

def remoteTest : Test := 𝓕 remoteWave

lemma remote_total : (∫ a, remoteTest a) = 1 := by
  rw [← inv_at_zero,remoteTest,fourierInv_fourier_eq,remoteWave,dampedWave_apply (by simp),
    coneFilter_zero]
  simp [phase_split]

def stretch (n : ℕ) : X →L[ℝ] X := (node n)⁻¹ • ContinuousLinearMap.id ℝ X

lemma stretch_apply (n : ℕ) (a : X) : stretch n a = (node n)⁻¹ • a := rfl

lemma remote_near (n : ℕ) {ξ : X} (hξ : weakFuture ξ) :
    ∀ᶠ p in 𝓝 ξ, remoteWave (stretch n p) =
      exp (2 * π * ((-(node n)⁻¹:ℝ):ℂ) * p 3) := by
  have hp : weakFuture (stretch n ξ) :=
    weak_closed_smul hξ (inv_nonneg.mpr (node_pos n).le)
  filter_upwards [((stretch n).continuous.tendsto ξ).eventually (coneFilter_near hp)] with p h
  rw [remoteWave,dampedWave_apply (by simp),h,one_mul,stretch_apply]
  simp [phase_split]
  ring_nf

lemma Before.retreat_profile (h : Before g) (n : ℕ) (p : X) :
    (h.retreat n).profile p =
      exp (2 * π * ((-(node n)⁻¹:ℝ):ℂ) * p 3) * h.profile p := by
  rw [Before.profile_apply,Before.profile_apply,← integral_const_mul,
    ← integral_add_left_eq_self _ (tick (-(node n)⁻¹))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Tubes.retreat,advance_apply,add_sub_cancel_left,phase_advance,exp_add]
  ring

def remote (n : ℕ) (u : Test) : Test := multiplier (stretch n) remoteWave u

lemma Before.retreat_near (h : Before g) (n : ℕ) {ξ : X} (hξ : weakFuture ξ) :
    ∀ᶠ p in 𝓝 ξ, (h.retreat n).profile p = remote n h.profile p := by
  filter_upwards [remote_near n hξ] with p hp
  rw [remote,mult_apply,hp,h.retreat_profile]

end ChargeLimit.Tubes
