import ChargeLimit.RadialPair

/-! The frequency cutoff in the open tube, including its value at
scale zero. Continuity is joint in the cutoff scale and the point of
the tube, using the same local test on a neighborhood of each point. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Tubes
open Ordered
variable {k : ℕ} {F : Functional k} (g : 𝓢(Bundle k,ℂ)) {z : ComplexPoints k}

open Classical in
def regularized (F : Functional k) (g : 𝓢(Bundle k,ℂ)) (r : ℝ) (z : ComplexPoints k) :=
  if hz : z ∈ tube k then F (radial g (fits_exists hz).choose r) else 0

lemma regularized_zero (F : Functional k) (hg : g 0 = 1) (z : ComplexPoints k) :
    regularized F g 0 z = continuation F z := by
  rw [regularized,continuation]
  split
  · apply congrArg F
    ext ξ
    rw [radial_apply,zero_smul,hg,one_mul]
  rfl

lemma Restricted.regularized_value (h : Restricted F) (r : ℝ) (hz : z ∈ tube k)
    {φ : 𝓢(Bundle k,ℂ)} (he : ∀ ξ ∈ jointCone k, ∀ᶠ p in 𝓝 ξ,
      φ p = g (r • p) * Complex.exp (exponent k z p)) : regularized F g r z = F φ := by
  rw [regularized,dif_pos hz]
  refine h.congr fun ξ hξ => ?_
  filter_upwards [(fits_exists hz).choose_spec ξ hξ,he ξ hξ] with p ha hb
  rw [radial_apply,ha,hb]

theorem Restricted.regularized_continuous (h : Restricted F) (a : ℝ) (hz : z ∈ tube k) :
    ContinuousAt (fun w : ℝ × ComplexPoints k => regularized F g w.1 w.2) (a,z) := by
  obtain ⟨δ,hδ,hm⟩ := cone_margin hz
  let y := imaginary z
  have hu : zone y δ ∈ 𝓝 z := (zone_open y δ).mem_nhds (center_mem z hδ)
  have ht := ((localTest_continuous y hδ).continuousAt hu).comp
    (continuous_snd.continuousAt (x:=(a,z)))
  apply (radial_pair_at F g continuous_fst.continuousAt ht).congr
  filter_upwards [(continuous_snd.tendsto (a,z)) hu,
    (continuous_snd.tendsto (a,z)) ((tube_open k).mem_nhds hz)] with w hw hw'
  symm
  refine h.regularized_value g _ hw' fun ξ hξ => ?_
  filter_upwards [local_fits hm hδ hw ξ hξ] with p hp
  rw [Function.comp_apply,radial_apply,hp]

end ChargeLimit.Tubes
