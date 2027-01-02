import HeldChart.Probability

/-! Subtract the new mean after the group translation. The input and output factors of the same positive comparison coupling cancel exactly in the real derivative. -/
namespace XuGap.HeldChart
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 Matrix NormedSpace Filter Topology
open scoped Matrix Matrix.Norms.Operator ContDiff
open MeasureTheory Set
open scoped ENNReal

def shift (g : ℝ) (a b : Fin 3 → ℝ) (V : SU2) (z : Fin 3 → ℝ) :=
  g⁻¹ • (translation V (a + g • z) - b)

variable {g : ℝ} (hg : 0 < g) (a b : Fin 3 → ℝ) (V : SU2) (z : Fin 3 → ℝ)

include hg in
theorem return_mean :
    b + g • shift g a b V z = translation V (a + g • z) := by
  rw [shift,smul_inv_smul₀ hg.ne',add_sub_cancel]

include hg in
theorem shift_derivative : HasFDerivAt (shift g a b V)
    (fderiv ℝ (translation V) (a + g • z)) z := by
  let D := fderiv ℝ (translation V) (a + g • z)
  have e : g⁻¹ • (D.comp (g • ContinuousLinearMap.id ℝ (Fin 3 → ℝ))) = D := by
    ext v : 1
    simp [inv_smul_smul₀ hg.ne']
  have h : HasFDerivAt (translation V) D (a + g • z) :=
    ((translate V).differentiable (by simp) _).hasFDerivAt
  have l := (((hasFDerivAt_id (𝕜 := ℝ) z).const_smul g).const_add a)
  have c := ((h.comp z l).sub_const b).const_smul g⁻¹
  change HasFDerivAt _ D z
  rw [← e]
  exact c

include hg in
theorem shift_identity (hx : admissible (a + g • z)) : shift g a a 1 z = z := by
  unfold shift translation
  rw [mul_one,hx.1,add_sub_cancel_left,inv_smul_smul₀ hg.ne']

include hg in
theorem shift_inj {x y : Fin 3 → ℝ}
    (px : protectedPair (a + g • x) V) (py : protectedPair (a + g • y) V)
    (h : shift g a b V x = shift g a b V y) : x = y := by
  have e := congrArg (fun v => b + g • v) h
  simp only [return_mean hg] at e
  have ex : link (a + g • x) = link (a + g • y) := mul_right_cancel
    ((held_near px.2.1).self_of_nhds.symm.trans
      ((congrArg link e).trans (held_near py.2.1).self_of_nhds))
  have d := px.1.symm.trans ((congrArg (fun U => logarithm (fundamental U)) ex).trans py.1)
  exact (smul_right_injective _ hg.ne') (add_left_cancel d)

end
end XuGap.HeldChart
#print axioms XuGap.HeldChart.shift
#print axioms XuGap.HeldChart.return_mean
#print axioms XuGap.HeldChart.shift_derivative
#print axioms XuGap.HeldChart.shift_identity
#print axioms XuGap.HeldChart.shift_inj
