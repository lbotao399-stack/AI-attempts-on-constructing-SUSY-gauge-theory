import ChargeLimit.MeanWick

/-! Continuous choice of testing functions throughout the open tube.
Their pairing with every restricted distribution is prescribed.
Use only pointwise linearity to transfer a probability mean. -/
noncomputable section
open Paper Filter MeasureTheory FourierTransform
open scoped Topology SchwartzMap FourierTransform
namespace ChargeLimit.Tubes
open Physical Ordered GNS
variable {k : ℕ} {Z : Set (ComplexPoints k)}

theorem tube_section (hz : Z ⊆ tube k) :
    ∃ g : C(Z,𝓢(Bundle k,ℂ)), ∀ z : Z, ∀ F : Functional k, Restricted F →
      F (g z) = continuation F z := by
  let A (z : Z) : Set 𝓢(Bundle k,ℂ) :=
    {φ | ∀ F : Functional k, Restricted F → F φ = continuation F z}
  have hc (z : Z) : Convex ℝ (A z) := by
    intro φ hφ ψ hψ a b _ _ hab F hF
    rw [map_add,← Complex.coe_smul,← Complex.coe_smul,map_smul,map_smul,
      hφ F hF,hψ F hF,← add_smul,← Complex.ofReal_add,hab,Complex.ofReal_one,one_smul]
  apply exists_continuous_forall_mem_convex_of_local hc
  intro z
  obtain ⟨δ,hδ,hm⟩ := cone_margin (hz z.property)
  let Y := imaginary z.val
  let U := (Subtype.val : Z → ComplexPoints k) ⁻¹' zone Y δ
  have hu : U ∈ 𝓝 z :=
    (continuous_subtype_val.tendsto z) ((zone_open Y _).mem_nhds (center_mem _ hδ))
  refine ⟨U,hu,fun y => localTest Y δ y.val,
    (localTest_continuous Y hδ).comp continuous_subtype_val.continuousOn (fun _ h => h),?_⟩
  intro y hy F hF
  exact (hF.value (hz y.property) (local_fits hm hδ hy)).symm

def analyticValue (m : Word → ℂ) (l : Fin k → Paper.Field) (z : ComplexPoints k) :=
  continuation (frequency (distribution m l)) z

lemma analytic_test (hz : Z ⊆ tube k) :
    ∃ g : Z → 𝓢(Bundle k,ℂ), Continuous g ∧ ∀ (m : Word → ℂ), SpectralMoments m →
      ∀ (l : Fin k → Paper.Field) (z : Z), analyticValue m l z = distribution m l (g z) := by
  obtain ⟨g,hg⟩ := tube_section hz
  exact ⟨fun z => 𝓕 (g z),(fourierCLM ℂ _).continuous.comp g.continuous,
    fun m h l z => (hg z _ (h.restricted l)).symm⟩

end ChargeLimit.Tubes

namespace ChargeLimit.GNS.WordMean
open Physical Ordered Tubes
variable {S : Type} [MeasurableSpace S] {P : Measure S} [IsProbabilityMeasure P]
  {M : S → Word → ℂ} {m : Word → ℂ} {k : ℕ}

theorem analytic (h : WordMean P M m) (hs : ∀ᵐ s ∂P, SpectralMoments (M s))
    (l : Fin k → Paper.Field) {z : ComplexPoints k} (hz : z ∈ tube k) :
    MeanValue P (fun s => analyticValue (M s) l z) (analyticValue m l z) := by
  obtain ⟨g,_,hg⟩ := analytic_test (Set.Subset.refl (tube k))
  exact (h.joint (hs.mono fun _ u => ⟨u.fields,u.invariant⟩) l (g ⟨z,hz⟩)).congr
    (hs.mono fun _ u => (hg _ u l ⟨z,hz⟩).symm) (hg _ (h.spectral hs) l ⟨z,hz⟩).symm

end ChargeLimit.GNS.WordMean
