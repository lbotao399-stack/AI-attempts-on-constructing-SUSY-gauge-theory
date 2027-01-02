import WeightedTree.Series

/-! Borel measurability of the original ordered Berezin coefficient, with all permutations, all uncontracted slots, parity exclusions and the stated factorial denominator. -/
namespace XuGap.WeightedTree
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open B7ActualOldPhysicalConjugation B7ActualOldPhysicalColorGauge
open MeasureTheory
open scoped Matrix
variable {n : ℕ} [NeZero n] (g : Site n → SU2) (U : Config n) (β m : ℝ)

theorem ordered {X : Type} [MeasurableSpace X] {N k : ℕ}
    {A : X → Matrix (Fin N) (Fin N) ℂ} {F : X → Fin k → Fin N → ℂ}
    (ha : ∀ i j, Measurable (fun x => A x i j))
    (hf : ∀ i j, Measurable (fun x => F x i j)) :
    Measurable (fun x => orderedWord N k (A x) (F x)) := by
  by_cases h : N = 0
  · simp only [orderedWord,dif_pos h]
    exact measurable_const
  by_cases e : k ≤ N ∧ (N-k)%2 = 0
  · simp only [orderedWord,dif_neg h,if_pos e]
    apply Measurable.div_const
    refine Finset.measurable_fun_sum _ (fun π _ => Measurable.mul ?_ ?_)
    · exact measurable_const.mul (Finset.measurable_fun_prod _ (fun j _ => hf j _))
    exact Finset.measurable_fun_prod _ (fun _ _ => ha _ _)
  simp only [orderedWord,dif_neg h,if_neg e]
  exact measurable_const

theorem word_measurable {k : ℕ} {F : Config n → Fin k → Slot n → ℂ}
    (b : ∀ j i, Measurable (fun A => F A j i)) :
    Measurable (fun A => fieldWord A m k (F A)) := by
  unfold fieldWord
  exact ordered (A:=fun A => orderedMatrix (majoranaMatrix A m))
    (F:=fun A j i => F A j ((slotOrder n).symm i))
    (fun _ _ => entry _ _ _) (fun _ _ => b _ _)

theorem vacuum_measurable : Measurable (fun A : Config n => vacuum A m) := by
  simp_rw [← fieldWord_empty]
  exact word_measurable _ (fun _ _ => measurable_const)

end
end XuGap.WeightedTree
#print axioms XuGap.WeightedTree.ordered
#print axioms XuGap.WeightedTree.word_measurable
#print axioms XuGap.WeightedTree.vacuum_measurable
