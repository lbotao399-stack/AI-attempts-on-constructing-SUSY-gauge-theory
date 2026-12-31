import ChargeLimit.OrderedGraph
import ChargeLimit.AdvanceCut
import ChargeLimit.MeanWick

/-! The ordered estimate implies all the analytic and boundary
clauses of regularity. The continuous functional obtained from
Hahn-Banach is exactly the transform of the decoded moments. -/
noncomputable section
open Paper Filter MeasureTheory FourierTransform
open scoped Topology SchwartzMap FourierTransform
namespace ChargeLimit.Reconstruction
open Physical Ordered Tubes
variable {k : ℕ} {D : Data} {l : Fin k → Paper.Field} {F : Functional k}

lemma tuple_read (D : Data) (l : Fin k → Paper.Field) (f : Fin k → Test) :
    D.moment (tuple l f) = limUnder (𝓝[>] (0:ℝ)) (D.smeared l f) := by
  let g (w : Σ n, Fin n → Paper.Field × Test) := limUnder (𝓝[>] (0:ℝ))
    (D.smeared (fun i => (w.2 i).1) (fun i => (w.2 i).2))
  exact congrArg g (List.equivSigmaTuple.apply_symm_apply ⟨k,fun i => (l i,f i)⟩)

namespace Realizes
variable (h : Realizes D l F)
include h

lemma boundary (f : Fin k → Test) :
    (∀ t > 0, Integrable fun x : Points k => packet f x * D.extension l (shifted t x)) ∧
    Tendsto (D.smeared l f) (𝓝[>] 0) (𝓝 (F (𝓕⁻ (productTest f)))) := by
  have he (t : ℝ) (ht : 0 < t) (x : Points k) :
      D.extension l (shifted t x) = continuation F (shifted t x) :=
    h.provides.eq (shifted_inside ht x)
  have hb := h.cuts.edge (productTest f)
  constructor
  · intro t ht
    simp_rw [he t ht]
    exact integrable_product (hb.1 t ht)
  apply hb.2.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  simp only [Data.smeared,he t ht]
  exact volume_formula (fun x => packet f x * continuation F (shifted t x))

theorem moment (f : Fin k → Test) :
    D.moment (tuple l f) = F (𝓕⁻ (productTest f)) := by
  rw [tuple_read]
  exact (h.boundary f).2.limUnder_eq

theorem momentum : D.momentum l = F := by
  let A : Functional k := F.comp (fourierInvCLM ℂ _)
  have hA : ReadsProducts D.moment l A := by
    intro f P _ hP
    have he : P = productTest f := by ext1 x; rw [product_apply,hP]
    rw [he,h.moment]
    rfl
  rw [Data.momentum,hA.unique]
  ext1 φ
  change F (𝓕⁻ (𝓕 φ)) = F φ
  rw [fourierInv_fourier_eq]

end Realizes

theorem Envelope.regular (h : Envelope D) : Ordered.Regular D := by
  constructor
  · intro k l
    have hp := (h.realizes l).provides
    exact provides_congr l hp hp.eq
  intro k l f
  change _ ∧ Tendsto _ _ (𝓝 (D.moment (tuple l f)))
  rw [(h.realizes l).moment]
  exact (h.realizes l).boundary f

theorem envelope_iff : Envelope D ↔ ∀ {n} (l : Fin n → Paper.Field), Realizes D l (D.momentum l) := by
  constructor
  · intro h n l
    rw [(h.realizes l).momentum]
    exact h.realizes l
  exact fun h _ l => sample_iff.mpr ⟨_,h l⟩

theorem envelope_of_spectral (h : Ordered.Regular D) (hs : GNS.SpectralMoments D.moment) :
    Envelope D := by
  apply envelope_iff.mpr
  have he := (agrees_iff h hs.table.1).mpr hs.table.2.symm
  exact fun _ l => ⟨hs.restricted l,fun f hf => he _ l f hf⟩

end ChargeLimit.Reconstruction
