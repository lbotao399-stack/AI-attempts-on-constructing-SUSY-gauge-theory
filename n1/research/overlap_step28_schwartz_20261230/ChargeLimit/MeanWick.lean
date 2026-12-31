import ChargeLimit.MeanKernel
import ChargeLimit.WickTest

/-! The law commutes with reconstruction at every strictly ordered
Euclidean probe. All sector integrability and all integral equalities
follow from word means. No exchange of an analytic continuation
with a probability integral is postulated. -/
noncomputable section
open Paper MeasureTheory Filter FourierTransform
open scoped SchwartzMap FourierTransform
namespace ChargeLimit.GNS
open Physical Ordered Tubes
variable {S : Type} [MeasurableSpace S] {P : Measure S}
    {M : S → Word → ℂ} {m : Word → ℂ} {k : ℕ}
    (l : Fin k → Paper.Field) {f : 𝓢(Points k,ℂ)}

theorem SpectralMoments.restricted (h : SpectralMoments m) :
    Restricted (frequency (distribution m l)) := by
  let Z : Data := ⟨fun _ _ => 0⟩
  let R := hilbert h.fields.positive
  let W := R.prior h.invariant Z h.fields
  have hn : vacuumNumber (kinBase W) = m := funext fun w => R.moment h.invariant Z _ w
  have hs := Realization.spectrum W (R.canonical h.invariant Z h.fields) (hn.symm ▸ h.energy)
  rw [← hn]
  exact (represents_distribution W l).restricted hs

theorem wick (hf : TimeOrdered f) :
    ∃ φ : 𝓢(Bundle k,ℂ), ∀ a, SpectralMoments a →
      (Tubes.euclidean a).get l f = distribution a l φ := by
  obtain ⟨ψ,hψ⟩ := wick_test l hf
  exact ⟨𝓕 ψ,fun a h => hψ _ (h.restricted l)⟩

lemma MeanValue.congr {x y : S → ℂ} {u v : ℂ} (h : MeanValue P x u)
    (hx : x =ᵐ[P] y) (hu : u = v) : MeanValue P y v :=
  ⟨h.integrable.congr hx,(integral_congr_ae hx.symm).trans (h.mean.trans hu)⟩

variable [IsProbabilityMeasure P]

theorem WordMean.euclidean (h : WordMean P M m)
    (hs : ∀ᵐ s ∂P, SpectralMoments (M s)) (hf : TimeOrdered f) :
    MeanValue P (fun s => (Tubes.euclidean (M s)).get l f)
      ((Tubes.euclidean m).get l f) := by
  obtain ⟨φ,hφ⟩ := wick l hf
  exact (h.joint (hs.mono fun _ g => ⟨g.fields,g.invariant⟩) l φ).congr
    (hs.mono fun _ g => (hφ _ g).symm) (hφ _ (h.spectral hs)).symm

theorem WordMean.ordered {D : S → Data} (h : WordMean P (fun s => (D s).moment) m)
    (hs : ∀ᵐ s ∂P, WightmanData (D s)) (hf : TimeOrdered f) :
    MeanValue P (fun s => (D s).get l f) ((Tubes.euclidean m).get l f) := by
  exact (h.euclidean l (hs.mono fun _ g => (moment_axioms g).toSpectralMoments) hf).congr
    (hs.mono fun _ g => (euclidean_agrees g k l f hf).symm) rfl

end ChargeLimit.GNS
