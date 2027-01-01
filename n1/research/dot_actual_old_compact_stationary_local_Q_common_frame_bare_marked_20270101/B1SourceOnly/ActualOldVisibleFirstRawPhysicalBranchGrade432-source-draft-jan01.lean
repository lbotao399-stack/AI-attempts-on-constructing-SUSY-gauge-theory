import ActualOldVisiblePhysicalInputRawCharge432
import ActualOldVisibleIntegratedPhysicalActivity432
import ActualOldRawPolynomialAssignedCharge432

/-! Direct first physical arbitrary Raw input branch grade using original
polyAt canonical raw word and actual startup inherited signed basis,
comparison basis and selected O/C assignment. The actual original
branch scalar, neutral post source and full graph roles are retained.
No assumption K=1 and no structural pruning of zero coefficients. -/
noncomputable section
open scoped BigOperators
open LatticeGap LatticeCharacter OrderedIndex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualPathMatrixWickRead851
namespace ActualOldVisiblePhysical432

variable {N M : ℕ+} {Read : Type*}
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)] [LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))]

/-- The original actual raw branch scalar is applied once. Canonical
sorting sign and complete O/C assignment remain literal. c contains
only the other actual source coefficients/first divisor/physical
profiles; its genuine producer is retained separately. -/
theorem actualVisibleFirstRawAssignmentPostGrade432
    (a : ℝ) (U : Config N.val) (x : Site N.val)
    (P : Raw) (q t : ZMod 4)
    (hP : rawQuarter P = actualOldQuarterCharacter432 q • P)
    (b : ActualOldPhysicalPolynomialBranch432 N.val)
    (hb : b ∈ actualOldPhysicalPolynomialBranches432 a U x P)
    (σ : ℂ) (w : List (OldRawIndex N.val)) (hCanonical : actualOldRawCanonical b.2.2 = some (σ,w))
    (A C : List (SignedSlot (Slot N.val))) (hw : w.Nodup) (hA : A.Nodup) (hC : C.Nodup)
    (W : ActualOldResolvedWick432 N M Read)
    (hPlus : ∀ i j, actualOldNativeChiralSide432 i = false →
      ∀ p : W.Pplus.bank.Path i j,W.Pplus.bank.coef i j p = 0)
    (hMinus : ∀ i j, actualOldNativeChiralSide432 i = true →
      ∀ p : W.Pminus.bank.Path i j,W.Pminus.bank.coef i j p = 0)
    (h : ℝ) (d : ActualPhysicalAssignment (actualOldThreeListKey w A C hw hA hC)
      (actualOldResolvedOpen432 N M W).bank (actualOldResolvedPair432 N M W).bank)
    (G : OldInheritedExt432 M.val) (hG : actualOldExteriorCharge432 actualOldSignedCharge432 0 G)
    (c : ℂ)
    (hPrior : c ≠ 0 → b.2.1 ≠ 0 → (A.map actualOldSignedCharge432).sum = t)
    (hComp : c ≠ 0 → b.2.1 ≠ 0 → (C.map actualOldSignedCharge432).sum = 0) :
    actualOldExteriorCharge432 actualOldSignedCharge432 (q+t)
      (c • (G * ((b.2.1 * σ) • actualPathAssignmentVector
        (actualOldThreeListKey w A C hw hA hC)
        (actualOldResolvedOpen432 N M W).bank (actualOldResolvedPair432 N M W).bank h d))) := by
  by_cases hc : c = 0
  · rw [hc,zero_smul]
    exact actualOldExteriorChargeZero432 actualOldSignedCharge432 _
  by_cases hz : b.2.1 = 0
  · rw [hz,zero_mul,zero_smul,mul_zero,smul_zero]
    exact actualOldExteriorChargeZero432 actualOldSignedCharge432 _
  have he := actualOldRawPolynomialAssignedCharge432 a U x P q t hP b hb hz σ w hCanonical
    A C hw hA hC (hPrior hc hz) (hComp hc hz) W hPlus hMinus h d
  simpa only [zero_add] using actualOldExteriorChargeSmul432 actualOldSignedCharge432 _ c _
    (actualOldExteriorChargeMul432 actualOldSignedCharge432 0 (q+t) _ _ hG he)

/-- Finite numbered branches and original coefficientwise conditional
integration; the actual same-Used source must register all original
terms (including structural zeros), not an abstract filtered list.
Numerical sum grade follows before any outer return. -/
theorem actualVisibleFirstRawNumberedSumGrade432
    {J Z : Type*} [Fintype J] [MeasurableSpace Z]
    (μ : MeasureTheory.Measure Z) (q : ZMod 4)
    (F : Z → J → CoeffExt (Out:=SignedSlot (Slot M.val)))
    (h : ∀ z j, actualOldExteriorCharge432 actualOldSignedCharge432 q (F z j)) :
    actualOldExteriorCharge432 actualOldSignedCharge432 q
      (actualCoefficientIntegral μ (fun z => ∑ j, F z j)) := by
  apply actualOldCoefficientIntegralCharge432
  intro z out hn
  by_contra hBad
  apply hn
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_contra hLive
  exact hBad (h z j out hLive)

end ActualOldVisiblePhysical432
