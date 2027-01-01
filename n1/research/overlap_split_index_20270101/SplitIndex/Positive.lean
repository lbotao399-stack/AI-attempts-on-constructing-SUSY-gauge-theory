import SplitIndex.Transverse

/-! Positive square correction for a slot with longitudinal shift minus identity. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
open WilsonCompare XuGap.ActualU1BlockShiftU01
namespace SplitIndex

variable {I : Type} [Fintype I] [DecidableEq I]
variable [Nonempty I] (W : WilsonFrame I)

omit [Nonempty I] [DecidableEq I] in
theorem squares (A : Matrix I I ℂ) : (star A * A).PosSemidef := by
  rw [Matrix.star_eq_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self A

def correctionAt (W : WilsonFrame I) (μ : Fin 4) (t : ℝ) :=
  t • (star (across W μ) + across W μ) + (t*t) • (star (across W μ) * across W μ)

theorem correction_pos (μ : Fin 4) {t : ℝ} (h : 0 ≤ t) :
    (correctionAt W μ t).PosSemidef := by
  have a (s : Finset (Fin 4)) : (∑ i ∈ s, star (W.inc i) * W.inc i).PosSemidef := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact Matrix.PosSemidef.zero
    | @insert i s h ih => rw [Finset.sum_insert h]; exact (squares _).add ih
  rw [correctionAt,across_identity]
  exact (scale_pos (a _) h).add (scale_pos (squares _) (mul_nonneg h h))

theorem correction_bound (μ : Fin 4) {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) :
    ‖correctionAt W μ t‖ ≤ 48 := by
  have a := across_bound W μ
  have b : ‖star (across W μ)‖ ≤ 6 := by rwa [norm_star]
  have c := mul_nonneg h.1 h.1
  have d : t*t ≤ 1 := (mul_le_mul h.2 h.2 h.1 zero_le_one).trans (by norm_num)
  unfold correctionAt
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg h.1,Real.norm_of_nonneg c]
  refine (add_le_add (mul_le_mul h.2 ((norm_add_le _ _).trans (add_le_add b a))
    (norm_nonneg _) zero_le_one) (mul_le_mul d ((norm_mul_le _ _).trans
      (mul_le_mul b a (norm_nonneg _) (by norm_num))) (norm_nonneg _) zero_le_one)).trans ?_
  norm_num

end SplitIndex

#print axioms SplitIndex.squares
#print axioms SplitIndex.correction_pos
#print axioms SplitIndex.correction_bound
