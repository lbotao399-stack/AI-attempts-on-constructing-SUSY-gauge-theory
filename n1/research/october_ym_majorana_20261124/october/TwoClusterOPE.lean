-- SPDX-License-Identifier: Apache-2.0
import YM.Independent.Core

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open Function Filter Table OPE OPE.Orbits
open scoped Topology BigOperators

variable {G : Gauge} {C : Family G} {S : Table C.book} {p : Extraction.Order}
    {F : Spec.Final C p S} {Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin}
    {L : EveryPhase.Almanac F} {hG : G.Simple} {I J N : Type} [Fintype I] [Fintype J]
    {d : I → ℕ} {e : J → ℕ} {φ : Filter N} [φ.NeBot]
    {r : N → ℝ} {x : N → I → E4} {y : N → J → E4} {o u : N → E4}

/-- Both sets of insertions can collapse at the SAME radius. Only the
    distance from the first center to every point of the second cluster
    is bounded below independently of the radius. -/
theorem two_cluster_remainder
    (H : Independent.Core.{0,0} hG F L Q) (v : Labels S d) (w : Labels S e)
    (z : N → Viewers F) (m : ℕ) {M M' η η' δ ε : ℝ}
    (hr : Tendsto r φ (𝓝[>] 0)) (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hη : 0 < η) (hη' : 0 < η') (hδ : 0 < δ) (hε : 0 < ε)
    (hx : ∀ᶠ i in φ, WithinRoom (r i) M η (x i) (o i))
    (hy : ∀ᶠ i in φ, WithinRoom (r i) M' η' (y i) (u i))
    (hxy : ∀ᶠ i in φ, ∀ j, δ ≤ ‖o i - y i j‖) :
    ∀ᶠ i in φ, ‖formula F Q (x i) (o i) v (y i) w m (z i)‖ ≤
      r i ^ ((m : ℝ) + 1 - weight d - weight e - ε) := by
  let A := fun i => run (r i)
  have ha : Tendsto A φ atTop := run_towards hr
  obtain ⟨he, hk⟩ := room_regime hr hM hη hx
  have hs := (room_regime hr hM' hη' hy).2
  have sep : Intervals φ A 0 (fun i => sole (o i)) y := by
    intro b hb
    have hsmall := (RateIs.const ha hδ).overtakes (RateLE.exp (-b) ha) ha (neg_lt_zero.mpr hb)
    filter_upwards [hxy, hsmall] with i hi ht
    exact fun _ j => ht.trans_le (hi j)
  have hrate := balance_rate F Q H.services ha v he hk (by norm_num) z w sep hs
    (by norm_num) (by norm_num) m (by norm_num)
  have hb := ((loglife hr).rpow ((m : ℝ) + 1 - weight d - weight e - ε)).outweigh hrate
    (by linarith) ha
  filter_upwards [hb] with i hi
  simpa only [formula, ← tested_fields] using hi

/-- Gram conversion for a finite OPE. The high truncation is taken through
    degree 2D+1 so its squared-norm cost yields the desired norm cost at D.
    The Hilbert space may vary with the viewing phase. -/
theorem hilbert_finite_grade_remainder
    {N K : Type} [Fintype K] {φ : Filter N} {A : N → ℝ}
    {H : N → Type} [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    (ha : Tendsto A φ atTop) (W E : (i : N) → H i) (v : K → (i : N) → H i)
    (c : K → N → ℂ) (grade : K → ℕ) (D : ℕ) (w : ℝ)
    (he : ∀ i, E i = W i - ∑ k, c k i • v k i)
    (hraw : RateLE φ A (fun i => inner ℂ (W i) (E i)) (2 * (w - (D + 1))))
    (hsingle : ∀ k, RateLE φ A (fun i => inner ℂ (v k i) (E i)) (w - 2 * (D + 1)))
    (hcoef : ∀ k, RateLE φ A (c k) (w - grade k))
    (hv : ∀ k, RateLE φ A (fun i => ‖v k i‖) 0) :
    RateLE φ A (fun i => ‖W i - ∑ k ∈ Finset.univ.filter (fun k => grade k ≤ D),
      c k i • v k i‖) (w - (D + 1)) := by
  classical
  let z (k : K) (i : N) := (starRingEnd ℂ) (c k i) * inner ℂ (v k i) (E i)
  have hz (k : K) : RateLE φ A (z k) (2 * (w - (D + 1))) := by
    have hc : RateLE φ A (fun i => (starRingEnd ℂ) (c k i)) (w - grade k) :=
      (hcoef k).transfer (Eventually.of_forall fun i => by simp)
    exact (hc.mul (hsingle k)).mono (by have := Nat.cast_nonneg (α := ℝ) (grade k); linarith)
  have hsum := RateLE.sum (S := Finset.univ) ha (fun k _ => hz k)
  have hsq : RateLE φ A (fun i => inner ℂ (E i) (E i)) (2 * (w - (D + 1))) := by
    apply (hraw.sub hsum ha).congr
    exact Eventually.of_forall fun i => by
      calc
        _ = inner ℂ (W i - ∑ k, c k i • v k i) (E i) := by
          simp only [inner_sub_left, sum_inner, inner_smul_left, z]
        _ = _ := by rw [← he i]
  have hn : RateLE φ A (fun i => ‖E i‖) (w - (D + 1)) := by
    intro b hb
    filter_upwards [hsq (2 * b) (by linarith)] with i hi
    rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _), show 2 * b * A i = b * A i + b * A i by ring,
      Real.exp_add] at hi
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg (E i)) (Real.exp_nonneg _)).mp (by
      simpa only [sq] using hi)
  let high := Finset.univ.filter fun k => ¬grade k ≤ D
  let cost (k : K) (i : N) := ‖c k i‖ * ‖v k i‖
  have htail : RateLE φ A (fun i => ∑ k ∈ high, cost k i) (w - (D + 1)) := by
    apply RateLE.sum ha
    intro k hk
    have hd : D + 1 ≤ grade k := Nat.succ_le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hk).2)
    have hd' : (D : ℝ) + 1 ≤ grade k := by exact_mod_cast hd
    exact ((hcoef k).norm.mul (hv k)).mono (by linarith)
  apply (hn.add htail ha).transfer
  refine Eventually.of_forall fun i => ?_
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => grade k ≤ D)
    (fun k => c k i • v k i)
  have hid : W i - ∑ k ∈ Finset.univ.filter (fun k => grade k ≤ D), c k i • v k i =
      E i + ∑ k ∈ high, c k i • v k i := by
    rw [he i, ← hsplit]; dsimp [high]; abel
  rw [hid, Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg
    (add_nonneg (norm_nonneg _) (Finset.sum_nonneg (fun k _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))))]
  apply (norm_add_le _ _).trans
  exact add_le_add (le_refl _) (by simpa only [cost, norm_smul] using
    (norm_sum_le high (fun k => c k i • v k i)))

end YM.OctoberReview

#print axioms YM.OctoberReview.two_cluster_remainder
#print axioms YM.OctoberReview.hilbert_finite_grade_remainder
