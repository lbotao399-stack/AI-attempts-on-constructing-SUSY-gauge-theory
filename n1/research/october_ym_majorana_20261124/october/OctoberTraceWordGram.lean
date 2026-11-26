-- SPDX-License-Identifier: Apache-2.0
import TwoClusterOPE

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open Filter Function Table OPE OPE.Orbits
open scoped Topology

variable {G : Gauge} {C : Family G} {S : Table C.book} {p : Extraction.Order}
    {F : Spec.Final C p S} {Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin}
    {L : EveryPhase.Almanac F} {hG : G.Simple} {I J N : Type} [Fintype I] [Fintype J]
    {d : I → ℕ} {e : J → ℕ} {φ : Filter N} [φ.NeBot]
    {r : N → ℝ} {x : N → I → E4} {y : N → J → E4} {o : N → E4}

/-- The exterior may contain both a reflected shrinking pair and arbitrarily far
    fixed insertions. Only pair separation at scale r is required in the exterior. -/
theorem separated_word_gram_remainder
    (H : Independent.Core.{0,0} hG F L Q) (v : Labels S d) (w : Labels S e)
    (z : N → Viewers F) (m : ℕ) {M η η' δ ε : ℝ}
    (hr : Tendsto r φ (𝓝[>] 0)) (hM : 0 ≤ M) (hη : 0 < η) (hη' : 0 < η')
    (hδ : 0 < δ) (hε : 0 < ε)
    (hx : ∀ᶠ i in φ, WithinRoom (r i) M η (x i) (o i))
    (hy : ∀ᶠ i in φ, ∀ j k, j ≠ k → η' * r i ≤ ‖y i j - y i k‖)
    (hxy : ∀ᶠ i in φ, ∀ j, δ ≤ ‖o i - y i j‖) :
    ∀ᶠ i in φ, ‖formula F Q (x i) (o i) v (y i) w m (z i)‖ ≤
      r i ^ ((m : ℝ) + 1 - weight d - weight e - ε) := by
  let A := fun i => run (r i)
  have ha : Tendsto A φ atTop := run_towards hr
  obtain ⟨he,hk⟩ := room_regime hr hM hη hx
  have hs : Kept φ A 1 y := by
    have price : RateIs φ A (fun i => η' * r i) (-1) :=
      ((RateIs.const ha hη').mul (loglife hr)).swap (zero_add (-1))
    intro c hc
    filter_upwards [hy,price.overtakes (RateLE.exp (-c) ha) ha (by linarith)] with i apart floor
    exact fun j k ne => floor.trans_le (apart j k ne)
  have sep : Intervals φ A 0 (fun i => sole (o i)) y := by
    intro b hb
    have small := (RateIs.const ha hδ).overtakes (RateLE.exp (-b) ha) ha (neg_lt_zero.mpr hb)
    filter_upwards [hxy,small] with i separate floor
    exact fun _ j => floor.trans_le (separate j)
  have rate := balance_rate F Q H.services ha v he hk (by norm_num) z w sep hs
    (by norm_num) (by norm_num) m (by norm_num)
  have bound := ((loglife hr).rpow ((m : ℝ) + 1 - weight d - weight e - ε)).outweigh rate
    (by linarith) ha
  filter_upwards [bound] with i hit
  simpa only [formula, ← tested_fields] using hit

end YM.OctoberReview
#print axioms YM.OctoberReview.separated_word_gram_remainder
