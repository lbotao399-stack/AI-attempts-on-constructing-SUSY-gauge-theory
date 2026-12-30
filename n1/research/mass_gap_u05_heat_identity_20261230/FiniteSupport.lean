import ThermalWords.Coefficients

/-! Common finite word support and continuous coefficients on the link space for every polynomial in Good. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2VacuumSign XuGap.ActualU2SpinReality XuGap.ActualU2GWAlgebra
open XuGap.OriginalMeasure
variable {S T : Op n} {k : ℕ}

omit [NeZero n] in
theorem coeffs_add (w v : Obs n) : coeffs (w+v) = coeffs w + coeffs v :=
  map_add (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R:=ℂ) (X:=Slot n)) _ _

omit [NeZero n] in
theorem coeffs_scale (c : ℂ) (w : Obs n) : coeffs (c • w) = c • coeffs w :=
  map_smul (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R:=ℂ) (X:=Slot n)) _ _

omit [NeZero n] in
theorem coeffs_zero (n : ℕ) : coeffs (0:Obs n) = 0 :=
  map_zero (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R:=ℂ) (X:=Slot n))

theorem common_support (h : P ∈ Good n) :
    ∃ s : Finset (FreeMonoid (Slot n)), ∀ U, (coeffs (P U)).support ⊆ s := by
  classical
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨c,_,w,rfl⟩ := hf
    refine ⟨(coeffs w).support,fun U => ?_⟩
    rw [coeffs_scale]
    exact Finsupp.support_smul
  | zero => exact ⟨(coeffs (0:Obs n)).support,fun _ => Finset.Subset.refl _⟩
  | add p q _ _ ih jh =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨t,ht⟩ := jh
    refine ⟨s ∪ t,fun U => ?_⟩
    rw [Pi.add_apply,coeffs_add]
    exact Finsupp.support_add.trans (Finset.union_subset_union (hs U) (ht U))
  | smul c p _ ih =>
    obtain ⟨s,hs⟩ := ih
    refine ⟨s,fun U => ?_⟩
    rw [Pi.smul_apply,coeffs_scale]
    exact Finsupp.support_smul.trans (hs U)

theorem coeffs_cont (h : P ∈ Good n) (l : FreeMonoid (Slot n)) :
    Continuous (fun U => coeffs (P U) l) := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨c,hc,w,rfl⟩ := hf
    simp only [coeffs_scale,Finsupp.smul_apply,smul_eq_mul]
    exact hc.mul continuous_const
  | zero => simp [coeffs_zero,continuous_const]
  | add p q _ _ ih jh => simpa only [Pi.add_apply,coeffs_add,Finsupp.add_apply] using ih.add jh
  | smul c p _ ih =>
    simp only [Pi.smul_apply,coeffs_scale,Finsupp.smul_apply,smul_eq_mul]
    exact continuous_const.mul ih

#print axioms ThermalWords.coeffs_add
#print axioms ThermalWords.coeffs_scale
#print axioms ThermalWords.coeffs_zero
#print axioms ThermalWords.common_support
#print axioms ThermalWords.coeffs_cont

end ThermalWords
end
