import WeightedTree.Density

/-! Borel input for the infinite sign series starts with continuity of the literal Wilson hermitian kernel, including the physical seam and the real adjoint action. -/
namespace XuGap.WeightedTree
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open B7ActualOldPhysicalConjugation B7ActualOldPhysicalColorGauge
open MeasureTheory
open scoped Matrix
variable {n : ℕ} [NeZero n] (g : Site n → SU2) (U : Config n) (β m : ℝ)
open ActualU1GaugeAdmissionU01
open ActualU1GaugeContinuityU01

omit [NeZero n] in
theorem color (i j : Fin 3) : Continuous (fun v : SU2 => adjColor v i j) := by
  unfold adjColor
  exact continuous_const.mul (traceReal_continuous.comp
    (((continuous_const.mul fundamental_continuous).mul continuous_const).mul
      fundamental_continuous.matrix_conjTranspose))

theorem hopping (i : Fin 4) :
    Continuous (fun A : Config n => shift A i) := by
  apply continuous_matrix
  intro u v
  unfold shift
  by_cases h : v.1 = advance u.1 i ∧ u.2.1 = v.2.1
  · simp only [if_pos h]
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((color _ _).comp (continuous_apply (u.1,i))))
  simp only [if_neg h]
  exact continuous_const

theorem kernel : Continuous (wilsonH (n:=n)) := by
  unfold wilsonH wilsonX wilsonLap wilsonDiff
  refine continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun i _ => ?_))
  have t := hopping (n:=n) i
  exact (continuous_const.sub ((t.add t.matrix_conjTranspose).const_smul (1/2:ℂ))).add
    (continuous_const.mul ((t.sub t.matrix_conjTranspose).const_smul (1/2:ℂ)))

end
end XuGap.WeightedTree
#print axioms XuGap.WeightedTree.color
#print axioms XuGap.WeightedTree.hopping
#print axioms XuGap.WeightedTree.kernel
