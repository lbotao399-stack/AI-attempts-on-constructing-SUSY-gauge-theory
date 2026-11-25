-- SPDX-License-Identifier: Apache-2.0
import ScalarOPEWithSpectators
import YM.Trace2.Transfer

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Table YM.OPE YM.OPE.Orbits Function Filter
open scoped Topology BigOperators
variable {G : Gauge} {C : Family G} {S : Table C.book} {p : Extraction.Order}
    (F : Spec.Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)
    {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
    {d : I → ℕ} {e : J → ℕ} {f : L → ℕ}

/-- Eliminate the common degree-three coefficient between two spectator
    words, in possibly different character phases of the same table. -/
theorem crossed_spectator_remainder (hg : G.Simple) (ope : Nonperturbative.Headline.SeparatedOPE F Q)
    (a : Labels S d) (b : Labels S e) (b' : Labels S f)
    {M η c c' ε : ℝ} (hM : 0 ≤ M) (hη : 0 < η) (hc : 0 < c) (hc' : 0 < c') (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (x : I → E4) (o : E4), WithinRoom r M η x o →
      ∀ (y : J → E4) (y' : L → E4), ClearOf o y c → ClearOf o y' c' →
      ∀ (v w : Viewers F),
      let A := observe (spectator F v) y (names b)
      let B := observe (spectator F w) y' (names b')
      ‖whole (spectator F v) x a y b * B - whole (spectator F w) x a y' b' * A‖ ≤
        (‖B‖ + ‖A‖) * r ^ (4 - weight d - ε) := by
  filter_upwards [YM.OctoberReview.grade_three_factorization F Q hg ope a b hM hη hc hε,
      YM.OctoberReview.grade_three_factorization F Q hg ope a b' hM hη hc' hε] with r first second
  intro x o hx y y' clear clear' v w A B
  obtain ⟨z,hz,left⟩ := first x o hx
  obtain ⟨z',hz',right⟩ := second x o hx
  have eqn : z = z' := smul_left_injective ℂ (S.alive 3 F.room.kernel.laws) (hz.symm.trans hz')
  subst z'
  have errA := left y clear v
  have errB := right y' clear' w
  let X := whole (spectator F v) x a y b
  let Y := whole (spectator F w) x a y' b'
  change ‖X - z*A‖ ≤ _ at errA
  change ‖Y - z*B‖ ≤ _ at errB
  change ‖X*B - Y*A‖ ≤ _
  rw [show X*B-Y*A=(X-z*A)*B-(Y-z*B)*A by ring]
  apply (norm_sub_le ..).trans
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_right errA (norm_nonneg _))
    (mul_le_mul_of_nonneg_right errB (norm_nonneg _))).trans_eq (by ring)

/-- Vacuum measurement in one viewer removes the common coefficient, with
    all exterior words and the comparison viewer kept inside the radius. -/
theorem spectator_vacuum_remainder (hg : G.Simple) (ope : Nonperturbative.Headline.SeparatedOPE F Q)
    (a : Labels S d) (b : Labels S e) {M η c ε : ℝ}
    (hM : 0 ≤ M) (hη : 0 < η) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (x : I → E4) (o : E4), WithinRoom r M η x o → Injective x →
      ∀ (y : J → E4), ClearOf o y c → ∀ (v w : Viewers F),
      let A := observe (spectator F v) y (names b)
      ‖whole (spectator F v) x a y b - observe (spectator F w) x (names a)*A‖ ≤
        (1+‖A‖) * r ^ (4-weight d-ε) := by
  let empty : Empty → ℕ := Empty.elim
  let vac : Labels S empty := fun i => i.elim
  let y' : Empty → E4 := Empty.elim
  filter_upwards [crossed_spectator_remainder F Q hg ope a b vac hM hη hc zero_lt_one hε] with r bound
  intro x o hx inj y clear v w A
  have clear' : ClearOf o y' 1 := ⟨fun i => i.elim,fun i => i.elim⟩
  have hb := bound x o hx y y' clear clear' v w
  dsimp only at hb
  rw [card_zero_eq (spectator F w) (spectate F w).laws (names vac) y',mul_one,norm_one,
      whole_observed x a y' vac,Trace.observe_beside_empty (spectate F w).laws.toSymmetric x inj] at hb
  exact hb

end OctoberRecovery
#print axioms OctoberRecovery.crossed_spectator_remainder
#print axioms OctoberRecovery.spectator_vacuum_remainder
