import XuGap.Sprint40Plateau
import Mathlib.Analysis.Complex.Basic

/-!
# Translated tests and the size of a single fine Hessian entry

Use the bare finite physical law with no anchored auxiliary observation.
Only simultaneous lattice translations, including the compensating spin
signs, act in the calculation. An ordinary smooth joint test replaces a
fixed-site estimate. The estimates here are for the reassembled entries
from the full inverse, or the equivalent restricted source derivatives.
-/

namespace XuGap.Sprint40

open Finset Filter Topology

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- An AP translation permutes the second site. Its signs are included in
the transported profile and the kernel. Only equality of their product on
the actual support of the center test is needed. -/
theorem translatedSlice (K : X → Y → ℂ) (x : X) (g : Y → ℂ)
    (b : X → ℂ) (shift : X → Y ≃ Y) (moved : X → Y → ℂ)
    (h : ∀ z, b z ≠ 0 → ∀ y,
        K z (shift z y) * moved z (shift z y) = K x y * g y) :
    (∑ z : X, b z * ∑ y : Y, K z y * moved z y) =
      (∑ z : X, b z) * ∑ y : Y, K x y * g y := by
  rw [sum_mul]
  refine sum_congr rfl fun z _ => ?_
  by_cases hb : b z = 0
  · simp [hb]
  · rw [← Equiv.sum_comp (shift z) (fun y => K z y * moved z y)]
    simp_rw [h z hb]

/-- No asymptotic Riemann-sum error is needed if the translates of the
chosen bump form a partition of unity on each mesh coset. -/
theorem cosets [DecidableEq X] (b : X → ℂ) (a : ℂ) (M : ℕ)
    (classes : Fin (M ^ 4) → Finset X)
    (disjoint : ∀ i ∈ (univ : Finset (Fin (M ^ 4))), ∀ j ∈ univ, i ≠ j →
      Disjoint (classes i) (classes j))
    (covers : univ.biUnion classes = univ)
    (partition : ∀ i, (a * M) ^ 4 * ∑ x ∈ classes i, b x = 1)
    (hM : (M : ℂ) ≠ 0) :
    a ^ 4 * ∑ x, b x = 1 := by
  apply mul_left_cancel₀ (pow_ne_zero 4 hM)
  rw [← mul_assoc, ← mul_pow, mul_comm (M : ℂ) a]
  have he : (∑ x, b x) = ∑ i, ∑ x ∈ classes i, b x := by
    rw [← sum_biUnion disjoint, covers]
  rw [he, mul_sum]
  simp [partition]

/-- The weighted trace contribution per color equals a cell volume times
a bounded joint test divided by three. -/
theorem entryDensity (K : X → Y → ℂ) (x : X) (g : Y → ℂ)
    (b : X → ℂ) (shift : X → Y ≃ Y) (moved : X → Y → ℂ)
    (h : ∀ z, b z ≠ 0 → ∀ y,
        K z (shift z y) * moved z (shift z y) = K x y * g y)
    (a f u : ℂ) (hb : a ^ 4 * ∑ z, b z = 1)
    (hcolor : 3 * u = f * ∑ y, K x y * g y) :
    3 * u = a ^ 4 * (f * ∑ z, b z * ∑ y, K z y * moved z y) := by
  rw [translatedSlice K x g b shift moved h, hcolor, mul_left_comm (a ^ 4) f,
    ← mul_assoc (a ^ 4), hb, one_mul]

/-- A sparse set cannot retain a fixed amount of the signal. -/
theorem sampleBound {I : Type} (S : Finset I) (u : I → ℂ) (C cell : ℝ)
    (h : ∀ i ∈ S, ‖u i‖ ≤ C * cell) :
    ‖∑ i ∈ S, u i‖ ≤ C * (S.card * cell) := by
  calc
    _ ≤ ∑ i ∈ S, ‖u i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ S, C * cell := sum_le_sum h
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- Vary the set of observed coordinates arbitrarily at every cutoff. -/
theorem sparseLimit {I : ℕ → Type} (S : ∀ n, Finset (I n)) (u : ∀ n, I n → ℂ)
    (C : ℝ) (cell : ℕ → ℝ)
    (h : ∀ᶠ n in atTop, ∀ i ∈ S n, ‖u n i‖ ≤ C * cell n)
    (hs : Tendsto (fun n => ((S n).card : ℝ) * cell n) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ S n, u n i) atTop (𝓝 0) := by
  have hzero := hs.const_mul C
  rw [mul_zero] at hzero
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hzero)
  exact h.mono fun n hn => sampleBound (S n) (u n) C (cell n) hn

/-- At a box with nonzero reflected pair, the complete sum and a sparse
read differ asymptotically by the entire original pair. -/
theorem missedSignal {I : ℕ → Type} [∀ n, Fintype (I n)]
    (S : ∀ n, Finset (I n)) (u : ∀ n, I n → ℂ) (C : ℝ) (cell : ℕ → ℝ)
    (h : ∀ᶠ n in atTop, ∀ i ∈ S n, ‖u n i‖ ≤ C * cell n)
    (hs : Tendsto (fun n => ((S n).card : ℝ) * cell n) atTop (𝓝 0))
    (G : ℂ) (hG : G ≠ 0)
    (hfull : Tendsto (fun n => ∑ i, u n i) atTop (𝓝 G)) :
    Tendsto (fun n => (∑ i, u n i) - ∑ i ∈ S n, u n i) atTop (𝓝 G) ∧
      ¬ Tendsto (fun n => ∑ i ∈ S n, u n i) atTop (𝓝 G) := by
  have he := sparseLimit S u C cell h hs
  exact ⟨by simpa only [sub_zero] using hfull.sub he,
    fun hbad => hG (tendsto_nhds_unique hbad he)⟩

end XuGap.Sprint40

#print axioms XuGap.Sprint40.translatedSlice
#print axioms XuGap.Sprint40.cosets
#print axioms XuGap.Sprint40.entryDensity
#print axioms XuGap.Sprint40.sampleBound
#print axioms XuGap.Sprint40.sparseLimit
#print axioms XuGap.Sprint40.missedSignal
