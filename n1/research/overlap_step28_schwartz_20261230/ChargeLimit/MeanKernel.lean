import ChargeLimit.MeanFields
import ChargeLimit.MeanDensity

/-! The vector-valued kernel theorem transports all the word
identities to arbitrary Schwartz tests in several variables. No
measurability of a distribution-valued random variable is assumed. -/
noncomputable section
open Paper MeasureTheory Filter SchwartzKernel
open scoped Topology SchwartzMap
namespace ChargeLimit.GNS
open Physical Ordered Tubes
variable {S : Type} [MeasurableSpace S] {P : Measure S}
    {M : S → Word → ℂ} {m : Word → ℂ} {k : ℕ}

lemma LocalMoments.products (h : LocalMoments m) (l : Fin k → Paper.Field) :
    ReadsProducts m l (distribution m l) := by
  obtain ⟨T,W,_,he⟩ := h.cyclic
  rw [← he]
  exact fun f φ _ => represents_distribution W l f φ

namespace WordMean
variable (h : WordMean P M m) (hs : ∀ᵐ s ∂P, LocalMoments (M s))
include h hs

def vector (h : WordMean P M m) (w : Word) : Lp ℂ 1 P :=
  (h w).integrable.toL1 _

lemma separate (l : Fin k → Paper.Field) :
    Ordered.Separate (fun f => h.vector (tuple l f)) := by
  intro v i
  obtain ⟨a,b,he⟩ := split_slot l v i
  refine vector_form (a:=fun s g => M s (tuple l (Function.update v i g)))
    ?_ (fun g => (h _).integrable)
  simp only [he]
  exact hs.mono fun _ g => g.slot a b (l i)

theorem kernel (l : Fin k → Paper.Field) :
    ∃ A : 𝓢(Bundle k,ℂ) →L[ℂ] Lp ℂ 1 P,
      ∀ (f : Fin k → Test) (φ : 𝓢(Bundle k,ℂ)), (∀ x, φ x = ∏ j, f j (x j)) →
        A φ = h.vector (tuple l f) := by
  have hg := h.separate hs l
  obtain ⟨C,d,hC,hd⟩ := hg.estimate
  obtain ⟨B,hB⟩ := exists_kernel hg.multi C hC d hd
  let R : 𝓢(Bundle k,ℂ) →L[ℂ] 𝓢(Points k,ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ee X k).symm
  exact ⟨B.comp R,fun f φ e => hB f (R φ) (fun x => e ((ee X k).symm x))⟩

theorem joint (l : Fin k → Paper.Field) (φ : 𝓢(Bundle k,ℂ)) :
    MeanValue P (fun s => distribution (M s) l φ) (distribution m l φ) := by
  obtain ⟨A,hA⟩ := h.kernel hs l
  have he : ReadsProducts m l ((expectation P).comp A) := by
    intro f ψ _ e
    rw [ContinuousLinearMap.comp_apply,hA f ψ e,vector,expectation_value]
    exact (h _).mean
  let R : 𝓢(Points k,ℂ) →L[ℂ] 𝓢(Bundle k,ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ee X k)
  have ht (ψ : 𝓢(Points k,ℂ)) :
      (fun s => A (R ψ) s) =ᵐ[P] fun s => distribution (M s) l (R ψ) := by
    apply mean_ext (A.comp R) (fun s => (distribution (M s) l).comp R) (products_dense X k)
    rintro q ⟨f,hf,hq⟩
    have hr (x : Bundle k) : R q x = ∏ j, f j (x j) := hq (ee X k x)
    change (fun s => A (R q) s) =ᵐ[P] fun s => distribution (M s) l (R q)
    rw [hA f _ hr]
    exact (h _).integrable.coeFn_toL1.trans
      (hs.mono fun s g => (g.products l f (R q) hf hr).symm)
  let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ee X k).symm φ
  have hr : R ψ = φ := by
    ext x
    change φ ((ee X k).symm (ee X k x)) = φ x
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hw := ht ψ
  rw [hr] at hw
  rw [he.unique]
  exact ⟨(L1.integrable_coeFn (A φ)).congr hw,integral_congr_ae hw.symm⟩

end WordMean
end ChargeLimit.GNS
