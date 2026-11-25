-- SPDX-License-Identifier: Apache-2.0
import YM.Extraction.Pairs
import YM.Slice.Reflection

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Lattice YM.Cells YM.Extraction YM.Wilson MeasureTheory Filter
open scoped BigOperators Topology Matrix.Norms.Frobenius

/-- The exact Gram pairing of two individual-site words in the public Wilson law. -/
theorem raw_site_gram {G : Gauge} (C : Family G) (H : C.Makes)
    {N p j k : ℕ} (K : Cut (C.side N p)) (v : Fin j → C.book.Token)
    (w : Fin k → C.book.Token) (x : Fin j → YM.Lattice.Site (C.side N p))
    (y : Fin k → YM.Lattice.Site (C.side N p)) (fine : C.sufficient N v) :
    C.numeric N p (Fin.append (C.book.reflectedToken K.pos ∘ v) w)
      (Fin.append (K.reflect ∘ x) y) =
      form (C.beta N p) K (fun U => ∏ i, C.seen (w i) (y i) U)
        (fun U => ∏ i, C.seen (v i) (x i) U) := by
  rw [C.num]
  unfold form moment
  apply integral_congr_ae
  filter_upwards with U
  simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, Function.comp_apply]
  simp_rw [fun i => Banks.reflectedK C (x i) H (v i) (K := K) (fine i) U]
  rw [star_prod, mul_comm]

/-- The diagonal value is the smallest nonnegative constant in the inequality
    for all bounded measurable positive-half probes, including a null word. -/
theorem sharp_reflected_probe_bound {G : Gauge} {n : Side} (K : Cut n)
    {β : ℝ} (hβ : 0 ≤ β) (W : Config G n → ℂ) (inside : Interior K.sector W)
    {b : ℝ} (hb : 0 ≤ b) :
    (∀ V : Config G n → ℂ, Interior K.sector V →
      ‖form β K V W‖ ^ 2 ≤ b * ‖form β K V V‖) ↔ ‖form β K W W‖ ≤ b := by
  constructor
  · intro all
    have h := all W inside
    rcases eq_or_lt_of_le (norm_nonneg (form β K W W)) with zero | pos
    · simpa only [← zero] using hb
    · rw [pow_two] at h
      exact le_of_mul_le_mul_right h pos
  · intro bound V interior
    exact (cauchy (Slice.reflected_positive K β hβ) interior inside).trans
      (by simpa only [mul_comm b] using mul_le_mul_of_nonneg_left bound (norm_nonneg (form β K V V)))

end OctoberRecovery
#print axioms OctoberRecovery.raw_site_gram
#print axioms OctoberRecovery.sharp_reflected_probe_bound
