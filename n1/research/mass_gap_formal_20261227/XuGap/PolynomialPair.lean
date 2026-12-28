import XuGap.TimeExchange
import XuGap.DilationValue

/-!
# Separated fields from two actual polynomials at fixed locations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap


variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {e : GapScale} {C : ℝ} {m : ℕ} {b : ContDiffBump (0:ℝ)}

structure PolynomialPair (S : JointSpectrum H) (e : GapScale) (m : ℕ) (C : ℝ)
    (b : ContDiffBump (0:ℝ)) where
  left : CoreField S.resolution.smooth
  right : CoreField S.resolution.smooth
  p : Bool
  q : Bool
  first : SliceGrowth (left.corner e) m C
  second : SliceGrowth (right.corner e) m C
  gap : ∀ t s, |t| < b.rOut → |s| < b.rOut →
    fieldExchange p q (left.atTime e t).act (right.atTime e s).act

theorem fieldExchange.phase {R : Type} [Ring R] [Algebra ℂ R] {a d : R} {p q : Bool}
    (h : fieldExchange p q a d) : a*d = gradePhase p q • (d*a) := by
  rw [show a*d = _ from h,gradePhase]
  split <;> simp

variable (W : PolynomialPair S e m C b)

def PolynomialPair.fields : SeparatedFields Bool (S.rescaledPieces e) m C b where
  field i := if i then W.right.testField e W.second else W.left.testField e W.first
  odd i := if i then W.q else W.p
  spectral i := by
    split
    · exact (polynomialOrbit (S := S) e W.second).spectrum
    · exact (polynomialOrbit (S := S) e W.first).spectrum
  commute i j hij f g hf hg := by
    have ht (t : ℝ) (h : f t ≠ 0) : |t| < b.rOut := lt_of_not_ge (fun he => h (hf t he))
    have hs (s : ℝ) (h : g s ≠ 0) : |s| < b.rOut := lt_of_not_ge (fun he => h (hg s he))
    cases i <;> cases j
    · contradiction
    · exact W.left.test_commute e W.first W.right W.second _ _ _ fun t s ha hb =>
        (W.gap t s (ht t ha) (hs s hb)).phase
    · exact W.right.test_commute e W.second W.left W.first _ _ _ fun t s ha hb =>
        (W.gap s t (hs s hb) (ht t ha)).swap.phase
    · contradiction

theorem PolynomialPair.expand (K : ℝ) :
    W.fields.word timeLow [false,true] K =
    (W.left.testField e W.first).smear (timeDilate timeLow K) *
      (W.right.testField e W.second).smear (timeDilate timeLow K) := by
  rw [SeparatedFields.word_apply]
  simp [SeparatedFields.smoothWord,fields]

omit [CompleteSpace H] in
theorem JointSpectrum.slice_reading (n : ℕ) (x : S.resolution.smooth) (u : H) :
    ⟪u,(S.rescaledPieces e).read n x⟫_ℂ =
      ⟪((S.sliceIn e n).includeBand u : H),(x:H)⟫_ℂ := by
  rw [S.sliceRead,S.sliceIn_sum,Submodule.coe_sum,UnitResolution.slice,
    ContinuousLinearMap.sum_apply,inner_sum,sum_inner]
  exact Finset.sum_congr rfl (fun j _ => ((S.rescale e).band_self j u x).symm)

#print axioms XuGap.fieldExchange.phase
#print axioms XuGap.PolynomialPair.expand
#print axioms XuGap.JointSpectrum.slice_reading

end XuGap
