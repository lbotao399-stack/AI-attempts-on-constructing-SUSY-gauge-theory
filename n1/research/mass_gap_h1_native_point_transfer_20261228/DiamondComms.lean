import D4Bridge.DiamondPair

/-! Locality and graded commutation for any original rows
supported in the prescribed diamonds. -/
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
    (U : Ultrafilter ℕ) (he : ∀ i, 0 < e i)
    (P : OriginalLocalPair S e (fun i => (he i).le)) {η : ℝ}

theorem diamond_comms (hp : InDiamonds X a e he P η) (w : WardLocality X.fields) (x y : Momentum)
    (hx : apart (closedBall x η) (closedBall y η)) (i : ℕ) :
    let p := X.fields.parity a
    let L := shiftArray e P.F y i
    let A := shiftArray e P.F x i
    let B := shiftArray e P.G x i
    L * A = actualSameCoreSign p • (A * L) ∧
    L * B = actualSameCoreSign p • (B * L) ∧
    ∀ z : ℂ, Commute (gradedDiff (X.fields.susy.spin z) L p) A ∧
      Commute (gradedDiff (X.fields.susy.spin z) L p) B := by
  let p := X.fields.parity a
  have hO := scaled_apart (he i) hx
  have hl := (diamond_rows X a e he P hp w 0 i y).1
  have hr := diamond_rows X a e he P hp w 0 i x
  have hsame : actualParitySign p p = actualSameCoreSign p := by
    cases p <;> rfl
  have hop : actualParitySign (!p) p = 1 := by
    cases p <;> rfl
  dsimp only
  refine ⟨?_,?_,fun z => ?_⟩
  · rw [← hsame]
    exact actualLocalLinearRow_pair X.fields hO p p hl hr.1
  · rw [← hsame]
    exact actualLocalLinearRow_pair X.fields hO p p hl hr.2.1
  · have hv := (diamond_rows X a e he P hp w z i y).2.2
    have h1 := actualLocalLinearRow_pair X.fields hO (!p) p hv hr.1
    have h2 := actualLocalLinearRow_pair X.fields hO (!p) p hv hr.2.1
    rw [hop,one_smul] at h1 h2
    exact ⟨h1,h2⟩

theorem diamond_locality (hp : InDiamonds X a e he P η) (w : WardLocality X.fields) :
    ActualSameCoreLocality (actualJointSpectrum U S e (fun i => (he i).le) he) (actualNativeSuperalgebra X e he U) η (P.act U S e (fun i => (he i).le) he)
      (P.back U S e (fun i => (he i).le) he) (X.fields.parity a) := by
  let A := frontRow e he P
  let B := backRow e he P
  let p := X.fields.parity a
  intro x y hx
  have h := diamond_comms X a e he P hp w x y hx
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

#print axioms XuGap.NativeSchwartz.diamond_comms
#print axioms XuGap.NativeSchwartz.diamond_locality
end XuGap.NativeSchwartz
