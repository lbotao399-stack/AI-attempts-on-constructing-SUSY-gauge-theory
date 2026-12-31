import ChargeLimit.GraphExtension
import ChargeLimit.WickTest

/-! An orderwise dual estimate on the measured Euclidean data.
There is one seminorm per label list. The test representative is
fixed independently of every correlation or lattice ensemble. -/
noncomputable section
open Paper Filter FourierTransform
open scoped SchwartzMap FourierTransform
namespace ChargeLimit.Reconstruction
open Physical Ordered Tubes

variable {k : ℕ} {D : Data} {l : Fin k → Paper.Field}

inductive Sample (D : Data) (l : Fin k → Paper.Field) : 𝓢(Bundle k,ℂ) × ℂ → Prop
  | ordered (f : 𝓢(Points k,ℂ)) (hf : TimeOrdered f) :
      Sample D l ((wick_test l hf).choose,D.get l f)
  | outside (n : ℕ) (g : Test) (hg : ∀ x ∈ allowed n, g x = 0) (φ : 𝓢(Bundle k,ℂ)) :
      Sample D l (multiplier (tailSum k n) g φ,0)

def Envelope (D : Data) : Prop :=
  ∀ {k} (l : Fin k → Paper.Field), Controlled {z | Sample D l z}

structure Realizes (D : Data) (l : Fin k → Paper.Field) (F : Functional k) : Prop where
  cuts : Restricted F
  ordered : ∀ (f : 𝓢(Points k,ℂ)), TimeOrdered f → D.get l f = project l (continuation F) f

lemma Realizes.provides {F : Functional k} (h : Realizes D l F) :
    Provides D l (continuation F) := ⟨h.cuts.holomorphic,h.ordered⟩

theorem sample_iff :
    Controlled {z | Sample D l z} ↔ ∃ F : Functional k, Realizes D l F := by
  letI := (schwartz_withSeminorms ℂ (Bundle k) ℂ).toPolynormableSpace
  rw [controlled_iff]
  constructor
  · rintro ⟨F,hF⟩
    have h : Restricted F := fun n g hg φ => hF _ (Sample.outside n g hg φ)
    refine ⟨F,h,fun f hf => ?_⟩
    rw [(wick_test l hf).choose_spec F h]
    exact (hF _ (Sample.ordered f hf)).symm
  rintro ⟨F,h⟩
  refine ⟨F,fun z hz => ?_⟩
  change Sample D l z at hz
  cases hz with
  | ordered f hf =>
    exact ((wick_test l hf).choose_spec F h.cuts).symm.trans (h.ordered _ hf).symm
  | outside n g hg φ => exact h.cuts _ _ hg _

def Envelope.transform (h : Envelope D) (l : Fin k → Paper.Field) : Functional k :=
  (sample_iff.mp (h l)).choose

theorem Envelope.realizes (h : Envelope D) (l : Fin k → Paper.Field) :
    Realizes D l (h.transform l) :=
  (sample_iff.mp (h l)).choose_spec

lemma Realizes.unique {F G : Functional k} (h : Realizes D l F) (g : Realizes D l G) :
    F = G := by
  ext1 φ
  let P := 𝓕 φ
  have hf := (h.cuts.edge P).2
  have hg := (g.cuts.edge P).2
  have he : F (𝓕⁻ P) = G (𝓕⁻ P) := by
    refine tendsto_nhds_unique_of_eventuallyEq hf hg ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply MeasureTheory.integral_congr_ae
    filter_upwards with x
    rw [h.provides.unique g.provides (shifted_inside ht x.ofLp)]
  simpa only [P,FourierTransform.fourierInv_fourier_eq] using he

end ChargeLimit.Reconstruction
