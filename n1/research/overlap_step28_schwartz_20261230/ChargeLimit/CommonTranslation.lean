import ChargeLimit.VacuumMotion
import ChargeLimit.ConeConverse

/-! Translation invariance of the boundary row is already encoded
in the estimate at the total cut. Only homogeneous transformations
remain to be tested. -/
noncomputable section
open Paper Filter FourierTransform SchwartzKernel
open scoped Topology FourierTransform SchwartzMap InnerProductSpace
namespace ChargeLimit.Tubes
open Physical Ordered
variable {k : ℕ} {F : Functional k}

theorem Restricted.translation (h : Restricted F) (a : X) (φ : 𝓢(Bundle k,ℂ)) :
    F (modulate φ (diagonal k 0 a)) = F φ := by
  let g := modulate cap a
  have hg : g 0 = 1 := by simp [g,modulate_apply,cap_zero,wave]
  have hv := h.total g φ
  rw [hg,one_mul] at hv
  refine Eq.trans (h.congr ?_) hv
  intro ξ hξ
  have ht := (tailSum k 0).continuous.tendsto ξ
  rw [total_zero hξ] at ht
  filter_upwards [ht.eventually cap_near] with p hp
  simp only [g,mult_apply,modulate_apply,hp,one_mul,wave,dual_pair]
  rw [real_inner_comm a,mul_comm]

lemma modulate_product (a : X) (f : Fin k → Test) :
    𝓕⁻ (productTest (later 0 a f)) = modulate (𝓕⁻ (productTest f)) (diagonal k 0 a) := by
  apply (Function.LeftInverse.injective (show Function.LeftInverse (fun f : 𝓢(Bundle k,ℂ) => 𝓕⁻ f)
    (fun f => 𝓕 f) from fourierInv_fourier_eq))
  dsimp only
  ext1 x
  rw [transform_modulate,fourier_fourierInv_eq,fourier_fourierInv_eq,later_apply]

end ChargeLimit.Tubes

namespace ChargeLimit.Reconstruction
open Physical Physical.Frames Ordered GNS Tubes
variable {D : Data}

lemma Envelope.shift (h : Envelope D) (a : X) (v : Word) :
    D.moment (shiftWord a v) = D.moment v := by
  have he := later_joined [] v a
  simp only [List.nil_append,List.length_nil,joined] at he
  have hp := h.realizes (fun i => (v.get i).1)
  rw [← he,hp.moment,modulate_product,hp.cuts.translation,← hp.moment]
  simp only [tuple,Prod.mk.eta,List.ofFn_get]

theorem Envelope.translations (h : Envelope D) (a : X) :
    RowInvariant D.moment a 1 := by
  intro w
  rw [← motion_ket,motion_shift,read_ket,h.shift]

theorem Envelope.invariant_iff (h : Envelope D) (hp : Positive (entry D.moment)) :
    Invariant (entry D.moment) ↔ ∀ A, RowInvariant D.moment 0 A := by
  rw [hp.invariant_iff]
  refine ⟨fun h A => h _ _,fun hh a A w => ?_⟩
  have he := motion_mul a 0 1 A (ket w)
  rw [show event a 1 0 = a by simp [event],one_mul,motion_ket,motion_ket] at he
  rw [he,(h.translations a).sum,hh A]

end ChargeLimit.Reconstruction
