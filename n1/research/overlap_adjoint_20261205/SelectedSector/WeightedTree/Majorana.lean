import WeightedTree.Shift

/-! Conjugate the actual Wilson kernel and the massive Majorana matrix. The physical polarity is the original infinite series on the same finite space. -/
namespace XuGap.WeightedTree
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open B7ActualOldPhysicalConjugation B7ActualOldPhysicalColorGauge
open MeasureTheory
open scoped Matrix
variable {n : ℕ} [NeZero n] (g : Site n → SU2) (U : Config n) (β m : ℝ)

theorem wilson :
    wilsonH (PatchGap.gauge g U) = physicalGaugeConj n g (wilsonH U) := by
  change wilsonHFromShift n (shift (PatchGap.gauge g U)) =
    physicalGaugeConj n g (wilsonHFromShift n (shift U))
  rw [show shift (PatchGap.gauge g U) = fun i => physicalGaugeConj n g (shift U i)
    from funext (shift_move g U),wilsonHFromShift_congr]

theorem massive_move :
    massive (PatchGap.gauge g U) m = physicalGaugeConj n g (massive U m) := by
  simp only [massive,overlap,chir,map_add,map_smul,physicalGaugeConj_mul,physicalGaugeConj_one,
    physicalGaugeConj_liftSpin,physicalGaugeConj_polarity,wilson g U]

theorem majorana :
    majoranaMatrix (PatchGap.gauge g U) m =
      groupMatrix n 4 g * majoranaMatrix U m * (groupMatrix n 4 g)ᵀ := by
  rw [← physicalGaugeConj_apply,actualA_majoranaFromShift,actualA_majoranaFromShift,
    show shift (PatchGap.gauge g U) = fun i => physicalGaugeConj n g (shift U i)
      from funext (shift_move g U),majoranaFromShift_congr]

end
end XuGap.WeightedTree
#print axioms XuGap.WeightedTree.wilson
#print axioms XuGap.WeightedTree.massive_move
#print axioms XuGap.WeightedTree.majorana
