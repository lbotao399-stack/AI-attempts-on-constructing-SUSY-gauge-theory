import ChargeLimit.DualDensity
import ChargeLimit.PatchTests
import ChargeLimit.OneTable

/-! Universal approximation of every spectral test by single
measurements localized in any open patch of the ordered chamber.
No reference state or lattice action is used to choose the tests. -/
noncomputable section
open Paper Filter FourierTransform
open scoped Topology SchwartzMap FourierTransform
namespace ChargeLimit.Reconstruction
open Physical Ordered Tubes
variable {k : ℕ} {U : Set (Points k)} (l : Fin k → Paper.Field)

theorem readable_dense (hU : IsOpen U) (hne : (U ∩ chamber k).Nonempty) :
    Dense (readable U l : Set 𝓢(Bundle k,ℂ)) := by
  intro φ
  apply closure_of_duals (readable U l)
  intro F hF
  have hf : Restricted F := by
    intro n g hg ψ
    apply hF
    refine ⟨0,InPatch.zero _,fun G h => ?_⟩
    rw [h _ _ hg]
    simp [project]
  have hz : F = 0 := by
    apply patch_zero l hU hne hf
    intro f h
    obtain ⟨ψ,hψ⟩ := wick_test l h.1
    rw [hψ F hf]
    exact hF _ ⟨f,h,fun _ hv => (hψ _ hv).symm⟩
  rw [hz]
  rfl

structure Approximation (l : Fin k → Paper.Field) (U : Set (Points k))
    (φ : 𝓢(Bundle k,ℂ)) where
  test : ℕ → 𝓢(Points k,ℂ)
  localize : ∀ n, InPatch U (test n)
  representative : ℕ → 𝓢(Bundle k,ℂ)
  reads : ∀ n, ∀ F : Functional k, Restricted F →
    F (representative n) = project l (continuation F) (test n)
  limit : Tendsto representative atTop (𝓝 φ)

theorem approximation (hU : IsOpen U) (hne : (U ∩ chamber k).Nonempty)
    (φ : 𝓢(Bundle k,ℂ)) : Nonempty (Approximation l U φ) := by
  obtain ⟨p,hp,ht⟩ := mem_closure_iff_seq_limit.mp (readable_dense l hU hne φ)
  have h (n : ℕ) : ∃ f : 𝓢(Points k,ℂ), InPatch U f ∧
      ∀ F : Functional k, Restricted F → F (p n) = project l (continuation F) f := hp n
  choose g hg he using h
  exact ⟨⟨g,hg,p,he,ht⟩⟩

namespace Approximation
variable {l} {φ : 𝓢(Bundle k,ℂ)} (P : Approximation l U φ)

theorem recover {D : Data} (h : Envelope D) :
    Tendsto (fun n => D.get l (P.test n)) atTop (𝓝 (D.momentum l φ)) := by
  have hf := envelope_iff.mp h l
  refine ((D.momentum l).continuous.continuousAt.tendsto.comp P.limit).congr' ?_
  exact Eventually.of_forall fun n => (P.reads n _ hf.cuts).trans (hf.ordered _ (P.localize n).1).symm

end Approximation

theorem local_recovery (hU : IsOpen U) (hne : (U ∩ chamber k).Nonempty) (f : Fin k → Test) :
    ∃ p : ℕ → 𝓢(Points k,ℂ), (∀ n, InPatch U (p n)) ∧
      ∀ D : Data, Envelope D → Tendsto (fun n => D.get l (p n)) atTop
        (𝓝 (D.moment (tuple l f))) := by
  obtain ⟨P⟩ := approximation l hU hne (𝓕⁻ (productTest f))
  refine ⟨P.test,P.localize,fun D h => ?_⟩
  rw [(envelope_iff.mp h l).moment]
  exact P.recover h

end ChargeLimit.Reconstruction
