import ChargeLimit.EdgePairing
import ChargeLimit.ProductVolume

/-! The tube and boundary parts of Wightman reconstruction from
spectral support. The starting theory may have a completely arbitrary
continued function. We never use it. -/
noncomputable section
open Paper MeasureTheory Filter SchwartzKernel FourierTransform
open scoped Topology SchwartzMap FourierTransform
namespace ChargeLimit.Tubes
open Physical Ordered
variable {k : ℕ} {T : QuantumTheory} {W : SectorBase T} {Φ : Functional k}
    {l : Fin k → Paper.Field}

def Boundary (l : Fin k → Paper.Field) (m : Word → ℂ) (A : ComplexPoints k → ℂ) : Prop :=
  (∀ (f : Fin k → Test) (t : ℝ), 0 < t →
    Integrable fun x : Points k => packet f x * A (shifted t x)) ∧
  ∀ f : Fin k → Test, Tendsto (fun t => ∫ x : Points k, packet f x * A (shifted t x))
    (𝓝[>] 0) (𝓝 (m (tuple l f)))

theorem Represents.boundary (h : Represents W l Φ) (hs : SpectrumCondition T) :
    Boundary l (vacuumNumber (kinBase W)) (continuation (frequency Φ)) := by
  constructor
  · intro f t ht
    apply integrable_product
    exact ((h.restricted hs).edge (productTest f)).1 t ht
  intro f
  have ht := ((h.restricted hs).edge (productTest f)).2
  have he : frequency Φ (𝓕⁻ (productTest f)) = vacuumNumber (kinBase W) (tuple l f) := by
    change Φ (𝓕 (𝓕⁻ (productTest f))) = _
    rw [fourier_fourierInv_eq]
    exact h f _ (product_apply f)
  rw [he] at ht
  apply ht.congr'
  exact Eventually.of_forall fun t => volume_formula
    (fun x => packet f x * continuation (frequency Φ) (shifted t x))

theorem spectral_continuation (W : SectorBase T) (hs : SpectrumCondition T)
    (l : Fin k → Paper.Field) :
    ∃ A : ComplexPoints k → ℂ, DifferentiableOn ℂ A (tube k) ∧
      Boundary l (vacuumNumber (kinBase W)) A := by
  obtain ⟨Φ,h⟩ := moment_kernel W l
  exact ⟨_,(h.restricted hs).holomorphic,h.boundary hs⟩

end ChargeLimit.Tubes
