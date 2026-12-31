import ChargeLimit.ReflectedWave

/-! The total frequency is zero in the stronger multiplier sense.
Merely knowing the set-theoretic support would still permit normal
derivatives of a delta function and would not suffice here. -/
noncomputable section
open Paper Filter Complex
open scoped Topology SchwartzMap Real
namespace ChargeLimit.Tubes
open Physical Ordered
variable {k : ℕ} {F : Functional k}

lemma cap_near : ∀ᶠ p in 𝓝 (0:X), cap p = 1 := by
  filter_upwards [(unitBump X).eventuallyEq_one] with p hp
  change ((unitBump X) p:ℂ) = 1
  exact (congrArg Complex.ofReal (show unitBump X p = 1 from hp)).trans ofReal_one

lemma total_zero {ξ : Bundle k} (hξ : ξ ∈ jointCone k) : tailSum k 0 ξ = 0 :=
  (hξ 0).1 rfl

theorem Restricted.total (h : Restricted F) (g : Test) (φ : 𝓢(Bundle k,ℂ)) :
    F (multiplier (tailSum k 0) g φ) = g 0 * F φ := by
  have hu : F (multiplier (tailSum k 0) cap φ) = F φ := by
    refine h.congr fun ξ hξ => ?_
    have ht := (tailSum k 0).continuous.tendsto ξ
    rw [total_zero hξ] at ht
    filter_upwards [ht.eventually cap_near] with p hp
    rw [mult_apply,hp,one_mul]
  let d := g - g 0 • cap
  have hz : ∀ p ∈ allowed 0, d p = 0 := by
    intro p hp
    rw [hp.1 rfl]
    change g 0 - g 0 * cap 0 = 0
    rw [cap_zero,mul_one,sub_self]
  have he : multiplier (tailSum k 0) d φ =
      multiplier (tailSum k 0) g φ - g 0 • multiplier (tailSum k 0) cap φ := by
    ext p
    rw [mult_apply]
    change (g _ - g 0 * cap _) * φ p = multiplier _ g φ p - g 0 * multiplier _ cap φ p
    rw [mult_apply,mult_apply,sub_mul,mul_assoc]
  have ht := h 0 d hz φ
  rw [he,map_sub,map_smul,hu,sub_eq_zero] at ht
  exact ht

theorem Restricted.common_time (h : Restricted F) (t : ℝ) {φ ψ : 𝓢(Bundle k,ℂ)}
    (he : ∀ p, ψ p = exp (2*π*t*tailSum k 0 p 3) * φ p) :
    F ψ = F φ := by
  let g := cutWave one_pos (tick t)
  have hg (p : X) : g p = cap p * exp (2*π*t*p 3) := by
    simp [g,cutWave_apply,phase_split,mul_assoc]
  have h0 : g 0 = 1 := by simp [hg,cap_zero]
  have ha := h.total g φ
  rw [h0,one_mul] at ha
  refine Eq.trans (h.congr ?_) ha
  intro ξ hξ
  have ht := (tailSum k 0).continuous.tendsto ξ
  rw [total_zero hξ] at ht
  filter_upwards [ht.eventually cap_near] with p hp
  rw [mult_apply,hg,hp,one_mul,he]

end ChargeLimit.Tubes
