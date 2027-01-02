import ChargeTimePrimitive

/-! # A common spatial plateau for arbitrary time profiles -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Paper
open Filter LineDeriv MeasureTheory Set
open scoped Topology SchwartzMap ContDiff
noncomputable section

def temporalCut (t : ℝ → ℝ) (ht : HasCompactSupport t) (hdt : ContDiff ℝ ∞ t) :
    ℕ → 𝓢(Space,ℂ) :=
  chargeSequenceOf ht chargeSpatialBump.hasCompactSupport hdt chargeSpatialBump.contDiff

theorem temporalCut_apply {t : ℝ → ℝ} (ht : HasCompactSupport t) (hdt : ContDiff ℝ ∞ t)
    (R : ℕ) (x : Space) :
    temporalCut t ht hdt R x = chargeProfile t chargeSpatialBump R x := rfl

theorem temporalCut_isChargeSequence {t : ℝ → ℝ} (ht : HasCompactSupport t)
    (hdt : ContDiff ℝ ∞ t) (hi : ∫ τ, t τ = 1) :
    IsChargeSequence (temporalCut t ht hdt) :=
  isChargeSequence_of _ _ _ _ hi chargeSpatialBump.eventuallyEq_one

theorem temporalCut_test {t : ℝ → ℝ} (ht : HasCompactSupport t) (hdt : ContDiff ℝ ∞ t) :
    chargeTimeTest (temporalCut t ht hdt) = t := by
  funext τ
  have h0 (i : Fin 3) : i.castSucc ≠ (3:Fin 4) := by fin_cases i <;> decide
  simp [chargeTimeTest,temporalCut_apply,chargeProfile,h0,
    show (fun _ : Fin 3 => (0:ℝ)) = 0 from rfl,chargeSpatialBump.eventuallyEq_one.self_of_nhds]

theorem chargeAugment_test {h : ℕ → 𝓢(Space,ℂ)} (hh : IsChargeSequence h) (i : Fin 3) :
    chargeTimeTest (chargeAugment h i) = chargeTimeTest h := by
  obtain ⟨b,_,_,hb,_,he⟩ := hh.profiles
  funext τ
  let x : Space := EuclideanSpace.single 3 τ
  let e : Space := EuclideanSpace.single i.castSucc 1
  let p (s : ℝ) (j : Fin 3) := (x+s • e) j.castSucc / ((0:ℕ)+1:ℝ)
  have h0 (j : Fin 3) : j.castSucc ≠ (3:Fin 4) := by fin_cases j <;> decide
  have h1 : (3:Fin 4) ≠ i.castSucc := (h0 i).symm
  have hp : Continuous p := by
    apply continuous_pi
    intro j
    unfold p
    fun_prop
  have hz : p 0 = 0 := by
    funext j
    simp [p,x,h0]
  have hconst : (fun s : ℝ => h 0 (x + s • e)) =ᶠ[𝓝 0]
      (fun _ => (chargeTimeTest h τ : ℂ)) := by
    have ht := hp.tendsto 0
    rw [hz] at ht
    filter_upwards [ht.eventually hb] with s hs
    change b (p s) = 1 at hs
    rw [he,chargeProfile,show (x+s • e) 3 = τ by simp [x,e,h1],hs,Complex.ofReal_one,mul_one]
  have hd : ∂_{e} (h 0) x = 0 := by
    rw [SchwartzMap.lineDerivOp_apply,lineDeriv,hconst.deriv_eq]
    exact deriv_const _ _
  change (h 0 x + ((0:ℕ)+1:ℝ) • ∂_{e} (h 0) x).re = (h 0 x).re
  rw [hd,smul_zero,add_zero]

theorem temporalCut_deriv {p t u : ℝ → ℝ}
    (hp : HasCompactSupport p) (hdp : ContDiff ℝ ∞ p)
    (ht : HasCompactSupport t) (hdt : ContDiff ℝ ∞ t)
    (hu : HasCompactSupport u) (hdu : ContDiff ℝ ∞ u)
    (hd : ∀ τ, HasDerivAt p (t τ-u τ) τ) (R : ℕ) :
    ∂_{EuclideanSpace.single (3:Fin 4) (1:ℝ)} (temporalCut p hp hdp R) =
      temporalCut t ht hdt R - temporalCut u hu hdu R := by
  apply SchwartzMap.ext
  intro x
  let e : Space := EuclideanSpace.single 3 1
  let y (j : Fin 3) := x j.castSucc / ((R:ℝ)+1)
  have h0 (i : Fin 3) : i.castSucc ≠ (3:Fin 4) := by fin_cases i <;> decide
  have he : (fun s : ℝ => temporalCut p hp hdp R (x+s • e)) =
      (fun s : ℝ => (p (x 3 + s):ℂ) * (chargeSpatialBump y : ℂ)) := by
    funext s
    simp [e,y,temporalCut_apply,chargeProfile,h0]
  have hp' : HasDerivAt (fun s : ℝ => p (x 3+s)) (t (x 3)-u (x 3)) 0 := by
    have h := (hd (x 3 + 0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add (x 3))
    rw [add_zero,mul_one] at h
    exact h
  have hd' : HasDerivAt (fun s : ℝ => (p (x 3+s):ℂ) * (chargeSpatialBump y:ℂ))
      (((t (x 3)-u (x 3):ℝ):ℂ) * (chargeSpatialBump y:ℂ)) 0 :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hp').mul_const _
  rw [SchwartzMap.lineDerivOp_apply,lineDeriv,he,hd'.deriv,Complex.ofReal_sub,sub_mul]
  rfl

end
end Paper
