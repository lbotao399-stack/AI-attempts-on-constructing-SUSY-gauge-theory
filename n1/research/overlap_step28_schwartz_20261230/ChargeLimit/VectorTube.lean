import ChargeLimit.VectorSpectrum
import ChargeLimit.SpectralContinuation

/-! Spectral continuation between any invariant bra and the vacuum.
The full vector-valued distribution provides a representing Hilbert
vector at each point of the open tube. -/
noncomputable section
open Paper Filter MeasureTheory FourierTransform
open scoped FourierTransform InnerProductSpace
namespace ChargeLimit.Wedge
open Physical Ordered Tubes
variable {T : QuantumTheory} (W : SectorBase T) {k : ℕ}

def amplitude (x : T.H) (l : Fin k → Paper.Field) :=
  continuation (transform W x l)

lemma amplitude_vector (l : Fin k → Paper.Field) {z : ComplexPoints k} (hz : z ∈ tube k) :
    ∃ v : T.H, ∀ x, amplitude W x l z = ⟪x,v⟫_ℂ := by
  refine ⟨kernel W l (𝓕 (fits_exists hz).choose),fun x => ?_⟩
  rw [amplitude,continuation,dif_pos hz]
  rfl

theorem amplitude_analytic (hs : SpectrumCondition T) (x : Vacua.Fixed W)
    (l : Fin k → Paper.Field) :
    DifferentiableOn ℂ (amplitude W x l) (tube k) :=
  (transform_support W hs x l).holomorphic

theorem amplitude_boundary (hs : SpectrumCondition T) (x : Vacua.Fixed W)
    (l : Fin k → Paper.Field) :
    Boundary l (reading W x) (amplitude W x l) := by
  have h := transform_support W hs x l
  constructor
  · intro f t ht
    apply integrable_product
    exact (h.edge (productTest f)).1 t ht
  intro f
  have ht := (h.edge (productTest f)).2
  have he : transform W x l (𝓕⁻ (productTest f)) = reading W x (tuple l f) := by
    change density W x l (𝓕 (𝓕⁻ (productTest f))) = _
    rw [fourier_fourierInv_eq]
    exact density_product W l x f _ (product_apply f)
  rw [he] at ht
  apply ht.congr'
  exact Eventually.of_forall fun t => volume_formula
    (fun y => packet f y * amplitude W x l (shifted t y))

end ChargeLimit.Wedge
