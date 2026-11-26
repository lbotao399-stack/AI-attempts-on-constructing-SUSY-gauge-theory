-- SPDX-License-Identifier: Apache-2.0
import YM.Next.MAXWELL.House
import YM.TraceExtension.Foundation.Dilate

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open Maxwell Maxwell.Free Maxwell.Wick Analysis Tensor
open scoped BigOperators

private theorem row_pair (R : Ortho) (i k : Axis) :
    (∑ j, R.val i j * R.val k j) = kr i k := by
  have h := Matrix.mem_unitaryGroup_iff.mp R.property
  simpa only [kr_eq, Matrix.mul_apply, Matrix.star_apply, star_trivial, Matrix.one_apply]
    using! congrFun (congrFun h i) k

/-- Orthogonality of every pair of covariance rows, retaining both orientations. -/
theorem polarized_wedge (R : Ortho) (i j k l : Axis) :
    (∑ p : Axis, ∑ q : Axis, wedge R.val i j p q * wedge R.val k l p q) =
      2 * (kr i k * kr j l - kr i l * kr j k) := by
  have expand (a b c d : Axis) :
      (∑ p : Axis, ∑ q : Axis,
        (R.val a p * R.val b p) * (R.val c q * R.val d q)) = kr a b * kr c d := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, row_pair]
  calc
    _ = (∑ p : Axis, ∑ q : Axis, (R.val i p * R.val k p) * (R.val j q * R.val l q)) -
        (∑ p : Axis, ∑ q : Axis, (R.val i p * R.val l p) * (R.val j q * R.val k q)) -
        (∑ p : Axis, ∑ q : Axis, (R.val j p * R.val k p) * (R.val i q * R.val l q)) +
        (∑ p : Axis, ∑ q : Axis, (R.val j p * R.val l p) * (R.val i q * R.val k q)) := by
      simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      unfold wedge
      ring
    _ = _ := by simp only [expand]; ring

/-- The full ordered two-form contraction in the October free trace proof. -/
theorem maxwell_total_wedge (R : Ortho) :
    (∑ i : Axis, ∑ j : Axis, ∑ p : Axis, ∑ q : Axis, wedge R.val i j p q ^ 2) = 12*2 := by
  simp_rw [pow_two, polarized_wedge, kr_eq]
  norm_num +decide [Fin.sum_univ_four]

/-- The original traced field-strength covariance, derived from the four-index
    Gram matrix before the scalar average. -/
theorem maxwell_curl_squares {x : E4} (hx : x ≠ 0) :
    (∑ i, ∑ j, ∑ p, ∑ q, bareCurl i j p q x ^ 2) =
      (4*normal*(‖x‖^2)⁻¹^2)^2 * 24 := by
  simp_rw [fun i j p q => bare_formula i j p q hx, mul_pow, ← Finset.mul_sum]
  rw [maxwell_total_wedge]
  norm_num

open StressFlux Trace Labels Gauge Table Climb

private theorem two_word_sum {G : Gauge} {ι : Type*} [Fintype ι] (x : Points 2)
    (p : ι → WickPol G) (c : ℂ) :
    moment G x ![c • ∑ i, p i, c • ∑ j, p j] =
      c^2 * ∑ i, ∑ j, head x (p j) (p i) := by
  rw [← head_at, map_smul, map_sum]
  simp_rw [head_at, ← tail_at, map_smul, map_sum, tail_at]
  simp [← Finset.mul_sum, smul_eq_mul, pow_two, mul_assoc]

/-- Read the actual square4 label at both separated sites. Two Wick
    pairings and the ordered curvature sum give the entire coefficient. -/
theorem maxwell_wick_norm {G : Gauge} {L : Register G} {x : Points 2} (hx : x 0 ≠ x 1) :
    quad (Bel L) x (fun _ => fromPol (Bel L) (square4 G)) =
      ((3*(G.lieDim : ℝ)/Real.pi^4*(‖x 0-x 1‖^8)⁻¹ : ℝ) : ℂ) := by
  let field (i : Axis × Axis) := reduceEq (pair G i.1 i.2 i.1 i.2).val
  have location : x ∈ conf 2 := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  have label : reduceEq (square4 G).val = (((1/4 : ℝ) : ℂ)) • ∑ i, field i := by
    unfold square4
    rw [show ∀ p : Label G 4, reduceEq (((1/4 : ℝ) • p).val) =
      (1/4 : ℝ) • reduceEq p.val from fun p => (reduceEq.toLinearMap.restrictScalars ℝ).map_smul ..]
    simp only [AddSubmonoidClass.coe_finsetSum, map_sum, Fintype.sum_prod_type, field,
      Complex.coe_smul]
  have pairs (i j : Axis × Axis) : head x (field j) (field i) =
      ((2*(G.lieDim : ℝ)) : ℂ) * ((bareCurl i.1 i.2 j.1 j.2 (x 0-x 1))^2 : ℝ) := by
    unfold field
    rw [chains_read G hx]
    unfold chains
    push_cast
    ring
  rw [free_polynomials location, show (fun _ : Fin 2 => reduceEq (square4 G).val) =
    ![(((1/4 : ℝ) : ℂ)) • ∑ i, field i, (((1/4 : ℝ) : ℂ)) • ∑ j, field j] from
      funext (Fin.forall_fin_two.mpr ⟨label, label⟩), two_word_sum]
  simp_rw [pairs, ← Finset.mul_sum, Fintype.sum_prod_type, ← Complex.ofReal_sum,
    maxwell_curl_squares (sub_ne_zero.mpr hx)]
  unfold normal
  push_cast
  field_simp
  ring

end YM.OctoberReview
#print axioms YM.OctoberReview.polarized_wedge
#print axioms YM.OctoberReview.maxwell_total_wedge
#print axioms YM.OctoberReview.maxwell_curl_squares
#print axioms YM.OctoberReview.maxwell_wick_norm
