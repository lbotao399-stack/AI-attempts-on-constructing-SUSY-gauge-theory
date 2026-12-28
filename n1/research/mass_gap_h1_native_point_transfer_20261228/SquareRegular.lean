import D4Bridge.SquarePair

/-! The two native energy bounds now follow from one original field. -/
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

theorem square_regular (h : SquareOrder S e (fifthArray S e (X.fields.form a)) U) :
    RegularRows X a e U he hu ha := by
  intro f η _ hη hf
  have hf' : LocalTest 1 f := fun x hx => lt_of_lt_of_le (hf hx) hη
  exact square_pair S e (fifthArray S e (X.fields.form a)) he
    (fifth_raw S e (X.fields.form a) he hu ha.growth.choose_spec.choose_spec) U h f hf'
    (fun i => (X.fields.smear a (fifthTest (he i) f)).act)
    (fun i => (X.fields.smear a (fifthTest (he i) f)).back)
    (fun i => (X.fields.smear a (fifthTest (he i) f)).formal)
    (physical_identifies X a e he hf)

#print axioms XuGap.NativeSchwartz.square_regular
end XuGap.NativeSchwartz
