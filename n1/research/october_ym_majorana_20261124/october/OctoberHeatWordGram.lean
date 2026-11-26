-- SPDX-License-Identifier: Apache-2.0
import YM.OS.Dynamics

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open OS Word
open scoped BigOperators InnerProductSpace NNReal

variable {G : Gauge} {L : Register G} {S : Table L} {a : Axis} (C : Chamber S a)

/-- A translated finite word combination represents the actual heat evolution. -/
theorem heat_on_voice (t : ℝ≥0) (p : Voice L a) :
    C.flow.E t (C.GNS.stems p) = timed C.GNS t p := by
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | single w c =>
    simp only [Kernel.Gram.stems, timed, Finsupp.linearCombination_single, map_smul,
      C.atBirth]

/-- Integer heat steps are implemented by one translation of each word. -/
theorem heat_steps (t : ℝ≥0) (r : ℕ) (p : Voice L a) :
    ((fun v : C.GNS.H => C.flow.E t v)^[r]) (C.GNS.stems p) =
      timed C.GNS (r • t) p := by
  rw [← heat_on_voice]
  induction r with
  | zero => simp [C.flow.eZero]
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, succ_nsmul', C.flow.time]
    rfl

/-- The source word table gives both slots of every shifted Gram matrix. -/
theorem shifted_gram {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (w : ι → Future L a) (t : ι → ℝ≥0) :
    inner ℂ (∑ i, c i • C.flow.E (t i) (C.GNS.plant (w i)))
      (∑ j, c j • C.flow.E (t j) (C.GNS.plant (w j))) =
      ∑ i, ∑ j, star (c i) * (c j *
        S.gram a (travel (w i) (t i)).val (travel (w j) (t j)).val) := by
  rw [sum_inner]
  simp only [← C.atBirth, inner_sum, inner_smul_left, inner_smul_right, C.GNS.measure]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  exact mul_left_comm ..

/-- Both even and odd Bernstein bins use this scalar geometric remainder. -/
theorem odd_bin_remainder (x : ℝ) (length : ℕ) :
    (1 - x)^2 * (∑ j ∈ Finset.range length, x^j) + x^length * (1-x) = 1-x := by
  induction length with
  | zero => simp
  | succ n ih =>
    calc
      _ = (1-x)^2 * (∑ j ∈ Finset.range n, x^j) + x^n * (1-x) := by
        rw [Finset.sum_range_succ, pow_succ x n]
        ring
      _ = _ := ih

end YM.OctoberReview
#print axioms YM.OctoberReview.heat_on_voice
#print axioms YM.OctoberReview.heat_steps
#print axioms YM.OctoberReview.shifted_gram
#print axioms YM.OctoberReview.odd_bin_remainder
