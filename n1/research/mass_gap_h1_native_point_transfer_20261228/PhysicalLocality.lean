import D4Bridge.NativePairing

/-! The locality hypothesis of the same-core measurement construction
follows from compact Ward locality for the original fields. -/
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

theorem physical_locality (w : WardLocality X.fields) :
    let P := physicalPair X a e he hu ha hf
    ActualSameCoreLocality (actualJointSpectrum U S e (fun i => (he i).le) he) (actualNativeSuperalgebra X e he U) η (P.act U S e (fun i => (he i).le) he)
      (P.back U S e (fun i => (he i).le) he) (X.fields.parity a) := by
  let P := physicalPair X a e he hu ha hf
  let A := frontRow e he P
  let B := backRow e he P
  let p := X.fields.parity a
  dsimp only
  intro x y hx
  have h := original_pairs X a e he hu ha hf w x y hx
  refine ⟨?_,?_,fun z => ?_⟩
  · exact row_locality e U he P.F A P.G P.F P.G B A B P.formal P.formal x y
      (actualSameCoreSign p) (fun i => (h i).1)
  · exact row_locality e U he P.F A P.G P.G P.F B B A P.formal (back_formal e he P) x y
      (actualSameCoreSign p) (fun i => (h i).2.1)
  · have hQ := fun x => spin_moves X e U he x z
    have hD (L : Module.End ℂ (actualJointSpectrum U S e (fun i => (he i).le) he).resolution.smooth) :
        gradedAction ((actualNativeSuperalgebra X e he U).spin z) p L = gradedDiff ((actualNativeSuperalgebra X e he U).spin z) L p := by
      cases p <;> rfl
    rw [actualShiftCore_gradedAny _ _ _ hQ,hD]
    exact ⟨spin_locality X e U he P.F A P.G P.F P.G B A B P.formal P.formal x y z p
        (fun i => ((h i).2.2 z).1),
      spin_locality X e U he P.F A P.G P.G P.F B B A P.formal (back_formal e he P) x y z p
        (fun i => ((h i).2.2 z).2)⟩

#print axioms XuGap.NativeSchwartz.physical_locality
end XuGap.NativeSchwartz
