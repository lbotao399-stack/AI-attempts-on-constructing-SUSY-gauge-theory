import ChargeLimit.VectorExtension
import ChargeLimit.SpectralMultiplier
import ChargeLimit.Continuity

/-! The joint kernel with values in the Hilbert space. Its scalar
pairings take arbitrary bras, including translation-invariant vectors
outside every field domain. -/
noncomputable section
open Paper Filter FourierTransform MeasureTheory
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace ChargeLimit.Wedge
open Physical Ordered Tubes
variable {T : QuantumTheory} (W : SectorBase T) {k : ℕ} (l : Fin k → Paper.Field)

def reading (x : T.H) (v : Word) := ⟪x,(vec (kinBase W) v:T.H)⟫_ℂ

lemma vector_form (a b : Word) (j : Paper.Field) :
    VectorForm fun f => (vec (kinBase W) (a ++ (j,f)::b):T.H) := by
  let V := kinBase W
  have hc := ((regular_field W j (vec V b)).apply (product_adj V a)).continuous
  let A : Test →L[ℂ] T.H := ⟨T.domain.subtype.comp (insertion V a j (vec V b)),hc⟩
  refine ⟨A,funext fun f => ?_⟩
  change (product T a (T.field j f (vec V b)):T.H) = _
  simp only [vec,product_append,product,Module.End.mul_apply]

theorem word_distribution :
    ∃ Y : 𝓢(Bundle k,ℂ) →L[ℂ] T.H,
      ∀ (f : Fin k → Test) (P : 𝓢(Bundle k,ℂ)), (∀ x, P x = ∏ j, f j (x j)) →
        Y P = vec (kinBase W) (tuple l f) := by
  have h : Separate fun f => (vec (kinBase W) (tuple l f):T.H) := by
    intro v i
    obtain ⟨a,b,he⟩ := split_slot l v i
    simp only [he]
    exact vector_form W a b _
  exact h.bundle

def kernel : 𝓢(Bundle k,ℂ) →L[ℂ] T.H := (word_distribution W l).choose

def density (x : T.H) (l : Fin k → Paper.Field) : Functional k :=
  (innerSL ℂ x).comp (kernel W l)

def transform (x : T.H) (l : Fin k → Paper.Field) := frequency (density W x l)

lemma density_product (x : T.H) (f : Fin k → Test) (P : 𝓢(Bundle k,ℂ))
    (hp : ∀ y, P y = ∏ j, f j (y j)) :
    density W x l P = reading W x (tuple l f) := by
  rw [density,ContinuousLinearMap.comp_apply,kernel,(word_distribution W l).choose_spec f P hp]
  rfl

lemma transform_eq (x : T.H) (φ : 𝓢(Bundle k,ℂ)) :
    transform W x l φ = ⟪x,kernel W l (𝓕 φ)⟫_ℂ := rfl

lemma transform_modulated (x : T.H) (n : ℕ) (a : X) (f : Fin k → Test)
    (P : 𝓢(Bundle k,ℂ)) (hp : ∀ y, P y = ∏ j, f j (y j)) :
    transform W x l (modulate (𝓕⁻ P) (diagonal k n a)) =
      reading W x (tuple l (later n a f)) := by
  apply density_product W l x (later n a f)
  intro y
  change 𝓕 (modulate (𝓕⁻ P) (diagonal k n a)) y = productTest (later n a f) y
  rw [transform_modulate,fourier_fourierInv_eq,later_apply,product_apply,hp]

end ChargeLimit.Wedge
