import MovingCut

/-! On the native fine field use an arbitrary nonzero wave scale.
The contraction on the whole domain and the reverse estimate on the
closed low space imply a kinetic restriction on the FULL kernel. -/

noncomputable section
open Finset XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01
open scoped InnerProductSpace Matrix
namespace XuGap.MovingObserver
set_option maxHeartbeats 1600000

variable {n : ℕ} [NeZero n] (U : Config n)
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
  (B : Fine n →ₗ[ℂ] Y)
  {μ σ ε : ℝ}

theorem invisible_projection (hs : 0 < σ) (he : 0 < ε)
    (hc : ∀ x, ‖B x‖^2 ≤ σ^2 * ‖x‖^2)
    (hl : ∀ x, low U μ x = x → σ^2 * ((1-ε) * ‖x‖^2) ≤ ‖B x‖^2)
    (v : Fine n) (hz : B v = 0) :
    ‖low U μ v‖^2 ≤ ε * ‖v‖^2 := by
  have ha := hc (low U μ v - (ε : ℂ) • v)
  rw [map_sub, map_smul, hz,smul_zero,sub_zero, low_distance] at ha
  have hb := le_of_mul_le_mul_left
    ((hl _ (low_twice U μ v)).trans ha) (sq_pos_of_pos hs)
  apply le_of_mul_le_mul_left _ he
  nlinarith

theorem full_kinetic (hμ : 0 ≤ μ) (hs : 0 < σ) (he : 0 < ε)
    (hc : ∀ x, ‖B x‖^2 ≤ σ^2 * ‖x‖^2)
    (hl : ∀ x, low U μ x = x → σ^2 * ((1-ε) * ‖x‖^2) ≤ ‖B x‖^2)
    (v : Fine n) (hz : B v = 0) :
    (1-ε)*μ * ‖v‖^2 ≤ ‖dirac U v‖^2 := by
  apply le_trans _ (high_energy U μ v)
  linarith [mul_le_mul_of_nonneg_left
    (invisible_projection U B hs he hc hl v hz) hμ]

variable [FiniteDimensional ℂ Y]

theorem uncut_hidden (hμ : 0 ≤ μ) (hs : 0 < σ) (he : 0 < ε)
    (hc : ∀ x, ‖B x‖^2 ≤ σ^2 * ‖x‖^2)
    (hl : ∀ x, low U μ x = x → σ^2 * ((1-ε) * ‖x‖^2) ≤ ‖B x‖^2)
    (q τ : ℝ) (hτ : τ ≤ (1-ε)*μ) : HiddenGap U B q τ := by
  intro v _ hz
  exact (mul_le_mul_of_nonneg_right hτ (sq_nonneg _)).trans
    (full_kinetic U B hμ hs he hc hl v ((normalized_zero_iff B v).mp hz))

theorem original_optimal (hμ : 0 ≤ μ) (hs : 0 < σ) (he : 0 < ε)
    (hc : ∀ x, ‖B x‖^2 ≤ σ^2 * ‖x‖^2)
    (hl : ∀ x, low U μ x = x → σ^2 * ((1-ε) * ‖x‖^2) ≤ ‖B x‖^2)
    (q τ : ℝ) (hτ : τ ≤ (1-ε)*μ) :
    OptimalRows (basis U) (activeEnergy (energy U) q τ) τ τ (B.comp (mask U q)) :=
  (hidden_iff_optimal U B q τ).mp (uncut_hidden U B hμ hs he hc hl q τ hτ)

#print axioms XuGap.MovingObserver.invisible_projection
#print axioms XuGap.MovingObserver.full_kinetic
#print axioms XuGap.MovingObserver.uncut_hidden
#print axioms XuGap.MovingObserver.original_optimal

end XuGap.MovingObserver
