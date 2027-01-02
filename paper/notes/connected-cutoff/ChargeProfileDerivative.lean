import ChargeLocalization
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-! # The original charge tests control their own spatial gradients -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Paper
open Filter LineDeriv MeasureTheory
open scoped SchwartzMap ContDiff Topology
noncomputable section
variable {h : ℕ → 𝓢(Space,ℂ)}

private theorem spatial_profile_smooth {t : ℝ → ℝ} {b : (Fin 3 → ℝ) → ℝ}
    (hi : ∫ τ, t τ = 1) (he : ⇑(h 0) = chargeProfile t b 0) :
    ContDiff ℝ ∞ b := by
  obtain ⟨τ,hτ⟩ : ∃ τ, t τ ≠ 0 := by
    by_contra! hz
    simp [hz] at hi
  let p (y : Fin 3 → ℝ) : Space := WithLp.toLp 2 (Fin.snoc y τ : Fin 4 → ℝ)
  have hp : ContDiff ℝ ∞ p := by
    apply PiLp.contDiff_toLp.comp
    apply contDiff_pi.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact contDiff_const
    · simp only [Fin.snoc_castSucc]
      exact (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).contDiff
  have hbe : b = fun y => (h 0 (p y)).re / t τ := by
    funext y
    have hs : (fun i : Fin 3 => p y i.castSucc / ((0:ℕ)+1:ℝ)) = y := by
      funext i
      simp [p]
    rw [he,chargeProfile,hs,show p y 3 = τ from rfl]
    simp [hτ,mul_div_cancel_left₀]
  rw [hbe]
  exact (Complex.reCLM.contDiff.comp ((h 0).smooth'.comp hp)).div_const _

/-- The added spatial derivative vanishes on the plateau. -/
def chargeAugment (h : ℕ → 𝓢(Space,ℂ)) (i : Fin 3) (R : ℕ) : 𝓢(Space,ℂ) :=
  h R + ((R:ℝ)+1) • (∂_{EuclideanSpace.single i.castSucc (1:ℝ)} (h R) : 𝓢(Space,ℂ))

private theorem spatial_profile_deriv (t : ℝ → ℝ) (b : (Fin 3 → ℝ) → ℝ)
    (hb : ContDiff ℝ ∞ b) (he : ∀ R, ⇑(h R) = chargeProfile t b R)
    (i : Fin 3) (R : ℕ) (x : Space) :
    chargeAugment h i R x = chargeProfile t (b + fun y => fderiv ℝ b y (Pi.single i 1)) R x := by
  let e : Space := EuclideanSpace.single i.castSucc 1
  let y : Fin 3 → ℝ := fun j => x j.castSucc / ((R:ℝ)+1)
  let v : Fin 3 → ℝ := ((R:ℝ)+1)⁻¹ • Pi.single i 1
  have hx (s : ℝ) : (x + s • e) 3 = x 3 := by
    have hi : (3:Fin 4) ≠ i.castSucc := by fin_cases i <;> decide
    simp [e,hi]
  have hy (s : ℝ) :
      (fun j : Fin 3 => (x + s • e) j.castSucc / ((R:ℝ)+1)) = y + s • v := by
    funext j
    by_cases hji : j = i
    · subst j
      simp [y,v,e,add_mul,div_eq_mul_inv]
    · simp [y,v,e,hji]
  have hp : (fun s : ℝ => h R (x + s • e)) =
      fun s => (t (x 3):ℂ) * (b (y + s • v) : ℂ) := by
    funext s
    rw [he,chargeProfile,hx,hy]
  have hv : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  have hd : HasDerivAt (fun s : ℝ => b (y + s • v)) (fderiv ℝ b y v) 0 := by
    have hg := ((hb.differentiable (by simp)) (y+(0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hv
    rw [zero_smul,add_zero] at hg
    exact hg
  have hd' : HasDerivAt (fun s : ℝ => (t (x 3):ℂ) * (b (y+s • v):ℂ))
      ((t (x 3):ℂ) * (fderiv ℝ b y v:ℂ)) 0 :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hd).const_mul _
  have hd'' : ∂_{e} (h R) x = (t (x 3):ℂ) * (fderiv ℝ b y v:ℂ) := by
    rw [SchwartzMap.lineDerivOp_apply,lineDeriv,hp,hd'.deriv]
  change h R x + ((R:ℝ)+1) • ∂_{e} (h R) x =
    (t (x 3):ℂ) * ((b y + fderiv ℝ b y (Pi.single i 1) : ℝ):ℂ)
  rw [hd'',he,chargeProfile]
  change (t (x 3):ℂ) * (b y:ℂ) + _ = _
  unfold v
  rw [map_smul,smul_eq_mul,Complex.real_smul]
  push_cast
  have hR : (R:ℂ)+1 ≠ 0 := by exact_mod_cast (by positivity : (R:ℝ)+1 ≠ 0)
  field_simp

namespace IsChargeSequence

theorem augment (hh : IsChargeSequence h) (i : Fin 3) :
    IsChargeSequence (chargeAugment h i) := by
  obtain ⟨b,ht,hi,hb,hc,he⟩ := hh.profiles
  have hd := spatial_profile_smooth (h:=h) hi (he 0)
  refine ⟨chargeTimeTest h,b + fun y => fderiv ℝ b y (Pi.single i 1),ht,hi,?_,
    hc.add (hc.fderiv_apply ℝ (Pi.single i 1)),spatial_profile_deriv _ _ hd he i⟩
  have hg : b =ᶠ[𝓝 0] (fun _ => (1:ℝ)) := hb
  filter_upwards [hb,hg.eventuallyEq_nhds] with y hy hy'
  simp [hy,hy'.fderiv_eq]

end IsChargeSequence

end
end Paper
