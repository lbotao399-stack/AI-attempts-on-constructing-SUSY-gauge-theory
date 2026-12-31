import ChargeLimit.TailSpectrum

/-! Spectral support of the joint momentum distribution, in multiplier
form. Continuity and the kernel theorem extend the physical test from
products to every Schwartz function of all the momenta. -/
noncomputable section
open Paper Filter SchwartzKernel FourierTransform MeasureTheory
open scoped FourierTransform SchwartzMap InnerProductSpace
namespace ChargeLimit.Tubes
open Physical Ordered

variable {k : ℕ} {T : QuantumTheory}

def frequency (Φ : Functional k) : Functional k :=
  Φ.comp (fourierCLM ℂ 𝓢(Bundle k,ℂ))

def Restricted (F : Functional k) : Prop :=
  ∀ (n : ℕ) (g : Test), (∀ x ∈ allowed n, g x = 0) →
    ∀ φ, F (multiplier (tailSum k n) g φ) = 0

variable {l : Fin k → Paper.Field} {W : SectorBase T} {Φ : Functional k}

lemma Represents.modulated (h : Represents W l Φ) (n : ℕ) (a : X)
    (f : Fin k → Test) (P : 𝓢(Bundle k,ℂ)) (hp : ∀ x, P x = ∏ j, f j (x j)) :
    frequency Φ (modulate (𝓕⁻ P) (diagonal k n a)) =
      vacuumNumber (kinBase W) (tuple l (later n a f)) := by
  apply h (later n a f)
  intro x
  change 𝓕 (modulate (𝓕⁻ P) (diagonal k n a)) x = productTest (later n a f) x
  rw [transform_modulate,fourier_fourierInv_eq,later_apply,product_apply,hp]

theorem Represents.restricted (h : Represents W l Φ) (hs : SpectrumCondition T) :
    Restricted (frequency Φ) := by
  intro n g hg
  let A := (frequency Φ).comp (multiplier (tailSum k n) g)
  let J : 𝓢(Bundle k,ℂ) →L[ℂ] 𝓢(Bundle k,ℂ) := fourierInvCLM ℂ _
  have hz : A.comp J = 0 := by
    apply functional_ext
    intro f P _ hp
    have he := (integrate_waves (frequency Φ) (𝓕⁻ P) (𝓕 g)
      (tailSum k n) (diagonal k n) (dual_pair n)).2
    rw [fourierInv_fourier_eq] at he
    simp_rw [fun a => h.modulated n a f P hp] at he
    exact he.symm.trans (translated_zero W hs l f g hg)
  intro φ
  have he : A (𝓕⁻ (𝓕 φ)) = 0 := DFunLike.congr_fun hz (𝓕 φ)
  rw [fourierInv_fourier_eq] at he
  exact he

end ChargeLimit.Tubes
