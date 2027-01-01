import D4Bridge.DiamondComms
import XuGap.ActualSameCoreMeasurementOrbit

/-! A measurement orbit from the same two regular rows. -/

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

theorem diamond_orbit (w : WardLocality X.fields)
    (hp : InDiamonds X a e he P η) (hη : 0 < η)
    (hR : EnergyRegular (actualN (actualJointSpectrum U S e (fun i => (he i).le) he)) (P.act U S e (fun i => (he i).le) he) ∧
      EnergyRegular (actualN (actualJointSpectrum U S e (fun i => (he i).le) he)) (P.back U S e (fun i => (he i).le) he))
    (seed : ShortSeed (1/16)) :
    ∀ t : ℝ, 0 < t → ∃ A : LocalReading (actualNativeSuperalgebra X e he U) (actualNativeGrading X e he U) η (actualSlopeCost seed.f),
      A.op = (actualJointSpectrum U S e (fun i => (he i).le) he).average η ((P.graph U S e (fun i => (he i).le) he).effect t) seed.f ∧
      ∃ (he0 : 0 < (1:ℝ)) (hr : 0 < η),
        Nonempty (MeasurementOrbit (actualNativeGrading X e he U) ((actualNativeSuperalgebra_generators X e he U 0).cutoff) he0 hr 24 (actualSlopeCost seed.f) ((actualJointSpectrum U S e (fun i => (he i).le) he).moving A.op 1 η)) := by
  intro t ht
  let T := (actualJointSpectrum U S e (fun i => (he i).le) he)
  let g := (actualNativeGrading X e he U)
  let G := (actualNativeSuperalgebra X e he U)
  let A := P.act U S e (fun i => (he i).le) he
  let B := P.back U S e (fun i => (he i).le) he
  let p := X.fields.parity a
  have adj := P.adjoint U S e (fun i => (he i).le) he
  have hP := (actualNativeD3_contract X U e he).2.1
  have hΓ := grade_moves X e U he
  have hq := spin_moves X e U he
  have h := diamond_parity X a e U he P hp
  have hl := diamond_locality X a e U he P hp w
  let R := actualSameCoreReading T G g η hη seed A B adj hR.1 hR.2 hP hΓ p h.1 h.2 t ht
  exact ⟨R,rfl,zero_lt_one,hη,⟨actualSameCoreMeasurementOrbit T G g η hη seed A B
    adj hR.1 hR.2 hP hq hΓ p h.1 h.2 hl 1 zero_lt_one t ht ((actualNativeSuperalgebra_generators X e he U 0).cutoff)⟩⟩

end XuGap.NativeSchwartz
