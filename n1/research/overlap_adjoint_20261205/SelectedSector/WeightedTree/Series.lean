import WeightedTree.Wilson

/-! Measurability holds for the original totalized infinite matrix sum. This is independent of any assumption of a uniform spectral gap off the admitted support. -/
namespace XuGap.WeightedTree
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open B7ActualOldPhysicalConjugation B7ActualOldPhysicalColorGauge
open MeasureTheory
open scoped Matrix
variable {n : ℕ} [NeZero n] (g : Site n → SU2) (U : Config n) (β m : ℝ)
local instance (k : ℕ) : MeasurableSpace (Op k) := borel _
local instance (k : ℕ) : BorelSpace (Op k) := ⟨rfl⟩
local instance (k : ℕ) : SecondCountableTopology (Op k) :=
  inferInstanceAs (SecondCountableTopology (Slot k → Slot k → ℂ))
local instance (k : ℕ) : TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Op k) :=
  inferInstanceAs (TopologicalSpace.IsCompletelyPseudoMetrizableSpace (Slot k → Slot k → ℂ))

omit [NeZero n] in
theorem term (k : ℕ) :
    Continuous (fun H : Op n => (signCoeff k : ℂ) • (slack H)^k) := by
  have h : Continuous (slack (n:=n)) :=
    continuous_const.sub ((continuous_id.pow 2).const_smul (1/256:ℂ))
  exact (h.pow k).const_smul (signCoeff k : ℂ)

omit [NeZero n] in
theorem series : Measurable (fun H : Op n => ∑' k : ℕ, (signCoeff k : ℂ) • (slack H)^k) :=
  Measurable.tsum fun k => (term k).measurable

omit [NeZero n] in
theorem sign : Measurable (polarity (n:=n)) :=
  (continuous_id.const_smul (1/16:ℂ)).measurable.mul series

theorem massive_measurable : Measurable (fun U : Config n => massive U m) := by
  have h : Measurable (overlap (n:=n)) :=
    (measurable_const.add (measurable_const.mul (sign.comp kernel.measurable))).const_smul (1/2:ℂ)
  exact measurable_const.add (h.const_smul ((1-m:ℝ):ℂ))

theorem entry (i j : Slot n) :
    Measurable (fun U : Config n => majoranaMatrix U m i j) := by
  have a : Continuous (fun M : Op n => M i j) :=
    continuous_apply_apply (ρ:=fun _ _ : Slot n => ℂ) i j
  have b : Measurable (fun U : Config n => majoranaMatrix U m) :=
    measurable_const.mul (massive_measurable m)
  exact a.measurable.comp b

end
end XuGap.WeightedTree
#print axioms XuGap.WeightedTree.term
#print axioms XuGap.WeightedTree.series
#print axioms XuGap.WeightedTree.sign
#print axioms XuGap.WeightedTree.massive_measurable
#print axioms XuGap.WeightedTree.entry
