import D4Bridge.FifthTest
import D4Bridge.RowParity
import XuGap.ActualConjugateSpaceTest
import XuGap.ActualWardLocalityParity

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

variable {η : ℝ} {f : SpaceTest} (hf : LocalTest η f)

theorem dual_test {η : ℝ} {f : SpaceTest} (hf : LocalTest η f) :
    LocalTest η (actualConjugateSpaceTest f) := by
  unfold LocalTest
  rw [actualConjugateSpaceTest_tsupport]
  exact hf

theorem original_parity (f : SpaceTest) :
    X.fields.grade.core * (X.fields.smear a f).act =
      if X.fields.parity a then -((X.fields.smear a f).act * X.fields.grade.core)
      else (X.fields.smear a f).act * X.fields.grade.core := by
  have h := congrArg (fun A => A * X.fields.grade.core) (actualSmear_parity_conjugate X.fields a f)
  rw [mul_assoc _ X.fields.grade.core, X.fields.grade.involutive,mul_one] at h
  rw [ite_mul] at h
  exact h.trans (if_congr Iff.rfl (by apply LinearMap.ext; intro v; rfl) rfl)

end XuGap.NativeSchwartz
