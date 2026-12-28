import D4Bridge.RowParity
import XuGap.ActualWardLocalityScaledRoster

/-! The given conjugate label represents the backward action on the
same diamond. The original parity is used on both native rows. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}

    {ι L : Type*} [Group L] [TopologicalSpace L]
    (X : ContinuumSector S L ι) (a : ι) (e : ℕ → ℝ)
    (U : Ultrafilter ℕ) (he : ∀ i, 0 < e i) (hu : ∀ i, e i ≤ 1)
    (ha : FifthBound (X.fields.form a))
variable {η : ℝ} {f : SpaceTest} (hf : LocalTest η f)

theorem dual_test {η : ℝ} {f : SpaceTest} (hf : LocalTest η f) :
    LocalTest η (actualConjugateSpaceTest f) := by
  unfold LocalTest
  rw [actualConjugateSpaceTest_tsupport]
  exact hf

theorem physical_back (i : ℕ) :
    (physicalPair X a e he hu ha hf).G i =
      (X.fields.smear (X.fields.conjugate a) (actualConjugateSpaceTest
        (fifthTest (he i) f))).act :=
  (actualContinuumSmear_adjoint X a _ _
    (compact_of_local (fifth_local (he i) hf))
    (compact_of_local (dual_test (fifth_local (he i) hf)))
    (actualConjugateSpaceTest_apply _)).symm

theorem original_parity (f : SpaceTest) :
    X.fields.grade.core * (X.fields.smear a f).act =
      if X.fields.parity a then -((X.fields.smear a f).act * X.fields.grade.core)
      else (X.fields.smear a f).act * X.fields.grade.core := by
  have h := congrArg (fun A => A * X.fields.grade.core) (actualSmear_parity_conjugate X.fields a f)
  dsimp only at h
  rw [mul_assoc _ X.fields.grade.core, X.fields.grade.involutive,mul_one] at h
  generalize X.fields.parity a = p at h ⊢
  cases p <;> simpa only [Bool.false_eq_true,if_false,if_true,neg_mul] using h

theorem physical_parity :
    let P := physicalPair X a e he hu ha hf
    let A := P.act U S e (fun i => (he i).le) he
    let B := P.back U S e (fun i => (he i).le) he
    ((actualNativeGrading X e he U).core * A = if X.fields.parity a then -(A * (actualNativeGrading X e he U).core) else A * (actualNativeGrading X e he U).core) ∧
    ((actualNativeGrading X e he U).core * B = if X.fields.parity a then -(B * (actualNativeGrading X e he U).core) else B * (actualNativeGrading X e he U).core) := by
  let P := physicalPair X a e he hu ha hf
  constructor
  · exact row_parity X e U he P.F ⟨⟨P.hF,P.hFt⟩,P.p,P.hB⟩ _
      (fun i => original_parity X a (fifthTest (he i) f))
  · refine row_parity X e U he P.G ⟨⟨P.hG,P.hGt⟩,P.q,P.hD⟩ _ ?_
    intro i
    unfold P
    rw [physical_back]
    simpa only [X.fields.same] using original_parity X (X.fields.conjugate a)
      (actualConjugateSpaceTest (fifthTest (he i) f))

#print axioms XuGap.NativeSchwartz.dual_test
#print axioms XuGap.NativeSchwartz.physical_back
#print axioms XuGap.NativeSchwartz.original_parity
#print axioms XuGap.NativeSchwartz.physical_parity
end XuGap.NativeSchwartz
