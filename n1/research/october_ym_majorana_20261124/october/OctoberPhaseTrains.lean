-- SPDX-License-Identifier: Apache-2.0
import YM.Ground.Moments
import YM.Phase.Unique

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview

open MeasureTheory Filter OS OS.Ground Word
open scoped Topology BigOperators InnerProductSpace

variable {G : Gauge} {L : Register G} {S : Table L} {V : Chamber S timeAxis}
    (P : Spread V) {R : P.Resolution} {T : R.X → Table L}

/-- A train of separated Wilson words measures the product of their
whole-word expectations in a single character, integrated over that character. -/
theorem character_train (h : R.Out) (hs : Steady V) (Y : S.Hierarchy)
    (ht : ∀ i, R.receives (T i) i) (q : List (Car L)) (hq : line q) :
    Tendsto (fun j => S.expect (Ground.all q j)) atTop
      (𝓝 (∫ i, (q.map fun w => (T i).expect w.1.val).prod ∂R.μ)) := by
  have hp (i : R.X) (words : List (Car L)) :
      R.character i (starU P (words.map Prod.fst)) =
        (words.map fun w => (T i).expect w.1.val).prod := by
    induction words with
    | nil => simp [starU]
    | cons w words ih =>
      change R.character i (M P w.1.val w.1.property * starU P (words.map Prod.fst)) =
        (T i).expect w.1.val * (words.map fun v => (T i).expect v.1.val).prod
      rw [map_mul, ih, Cluster.track P w.1.val w.1.property i (ht i)]
  have hz := (arcs P hs Y q hq).2
  rw [← h.ground, show (fun i => R.character i (starU P (q.map Prod.fst))) =
      (fun i => (q.map fun w => (T i).expect w.1.val).prod) from funext (fun i => hp i q)] at hz
  exact hz

/-- A reflected preparation squares the modulus of its character value. -/
theorem prepared_reading (h : R.Out) (b a : P.algebra) :
    (∫ i, star (R.character i b) * (R.character i a * R.character i b) ∂R.μ) =
      inner ℂ (b.val V.omega0) (a.val (b.val V.omega0)) := by
  have he := h.ground (star b * (a * b))
  simp only [map_mul,map_star] at he
  exact he.trans (ContinuousLinearMap.adjoint_inner_right b.val V.omega0 _)

/-- Evaluate the finite polynomial used to select measured character values. -/
theorem character_distance {n : ℕ} (w : Fin n → P.algebra) (z : Fin n → ℂ)
    (i : R.X) (l : ℝ) :
    R.character i (1 - (l : ℂ)⁻¹ • (∑ j, star (w j - z j • 1) * (w j - z j • 1))) =
      ((1 - l⁻¹ * ∑ j, ‖R.character i (w j) - z j‖^2 : ℝ) : ℂ) := by
  simp only [map_sub, map_one, map_smul, map_sum, map_mul, map_star, smul_eq_mul, mul_one,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_sum, Complex.ofReal_pow]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  exact mul_comm _ _

end YM.OctoberReview
#print axioms YM.OctoberReview.character_train
#print axioms YM.OctoberReview.prepared_reading
#print axioms YM.OctoberReview.character_distance
