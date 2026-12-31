import ChargeLimit.TubeTest
import ChargeLimit.WeakExponential

/-! Fourier-Laplace reconstruction of the holomorphic function in
the article's tube. No common cutoff across the whole tube is needed.
The function is independent of every cutoff choice. -/
noncomputable section
open Paper Filter Set Complex
open scoped Topology SchwartzMap
namespace ChargeLimit.Tubes
open Ordered
variable {k : ℕ} {F : Functional k} {z : ComplexPoints k}

def FitsPhase (z : ComplexPoints k) (φ : 𝓢(Bundle k,ℂ)) : Prop :=
  ∀ ξ ∈ jointCone k, ∀ᶠ x in 𝓝 ξ, φ x = exp (exponent k z x)

lemma local_fits {y : Bundle k} {δ : ℝ} (hm : Margin y δ) (hδ : 0 < δ)
    (hz : z ∈ zone y δ) : FitsPhase z (localTest y δ z) := by
  intro ξ hξ
  filter_upwards [hm.near_one hδ ξ hξ] with x hx
  rw [localTest_apply hδ hz,hx,one_mul]

lemma fits_exists (hz : z ∈ tube k) : ∃ φ, FitsPhase z φ := by
  obtain ⟨δ,hδ,hm⟩ := cone_margin hz
  exact ⟨_,local_fits hm hδ (center_mem _ hδ)⟩

open Classical in
def continuation (F : Functional k) (z : ComplexPoints k) :=
  if hz : z ∈ tube k then F (fits_exists hz).choose else 0

theorem Restricted.value (h : Restricted F) (hz : z ∈ tube k)
    {φ : 𝓢(Bundle k,ℂ)} (hg : FitsPhase z φ) : continuation F z = F φ := by
  rw [continuation,dif_pos hz]
  refine h.congr fun ξ hξ => ?_
  filter_upwards [(fits_exists hz).choose_spec ξ hξ,hg ξ hξ] with x ha hb
  exact ha.trans hb.symm

theorem Restricted.holomorphic (h : Restricted F) :
    DifferentiableOn ℂ (continuation F) (tube k) := by
  intro z hz
  obtain ⟨δ,hδ,hm⟩ := cone_margin hz
  let y := imaginary z
  have ho := zone_open y δ
  have hU := ho.mem_nhds (center_mem z hδ)
  have hc : DifferentiableOn ℂ (fun w => F (localTest y δ w)) (zone y δ) :=
    holomorphic_pairing (exponent k) ho (localTest_continuous y hδ)
      (g:=cutoff y δ) (fun _ hw => localTest_apply hδ hw) F
  have he : continuation F =ᶠ[𝓝 z] fun w => F (localTest y δ w) := by
    filter_upwards [hU,(tube_open k).mem_nhds hz] with w hw hw'
    exact h.value hw' (local_fits hm hδ hw)
  exact ((hc.differentiableAt hU).congr_of_eventuallyEq he).differentiableWithinAt

end ChargeLimit.Tubes
