import ChargeLimit.AngularExchange

/-! Converse covariance argument. Agreement on products identifies a
transformed tempered distribution. A test matching the phase near
the joint cone then gives the tube value. -/
noncomputable section
open Paper Filter FourierTransform
open scoped FourierTransform SchwartzMap
namespace ChargeLimit.Rotation
open Ordered Reconstruction Physical Tubes
variable {k : ℕ} {D : Data} {A : Spin} {z y : ComplexPoints k}

lemma momentum_ext {F G : Functional k}
    (h : ∀ f : Fin k → Test, F (𝓕⁻ (productTest f)) = G (𝓕⁻ (productTest f))) : F = G := by
  let J : 𝓢(Bundle k,ℂ) →L[ℂ] 𝓢(Bundle k,ℂ) := fourierInvCLM ℂ _
  have he : F.comp J = G.comp J := by
    apply functional_ext
    intro f P _ hp
    have hh : P = productTest f := by ext1 x; rw [product_apply,hp]
    subst P
    exact h f
  ext1 φ
  have hh := DFunLike.congr_fun he (𝓕 φ)
  change F (𝓕⁻ (𝓕 φ)) = G (𝓕⁻ (𝓕 φ)) at hh
  rwa [fourierInv_fourier_eq] at hh

lemma continue_row (hd : Envelope D) (hr : GNS.RowInvariant D.moment 0 A)
    (T : 𝓢(Bundle k,ℂ) →L[ℂ] 𝓢(Bundle k,ℂ))
    (ht : ∀ f : Fin k → Test, T (𝓕⁻ (productTest f)) = 𝓕⁻ (productTest (acted A f)))
    (hz : z ∈ tube k) (hy : y ∈ tube k)
    (hp : ∀ φ, FitsPhase z φ → FitsPhase y (T φ)) (l : Fin k → Paper.Field) :
    D.extension l z = ∑ m, matrix A l m * D.extension m y := by
  have he : D.momentum l = ∑ m, matrix A l m • (D.momentum m).comp T := by
    apply momentum_ext
    intro f
    rw [← (envelope_iff.mp hd l).moment,row_iff.mp hr l f,sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_apply,ContinuousLinearMap.comp_apply,ht,(envelope_iff.mp hd m).moment]
    rfl
  obtain ⟨φ,hφ⟩ := fits_exists hz
  have hl := envelope_iff.mp hd l
  rw [hl.provides.eq hz,hl.cuts.value hz hφ,he,sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hm := envelope_iff.mp hd m
  rw [hm.provides.eq hy,hm.cuts.value hy (hp φ hφ)]
  rfl

lemma real_row (hd : Envelope D) (hr : RowChecks D.moment)
    (l : Fin k → Paper.Field) (hz : z ∈ tube k) (t : ℝ) :
    D.extension l z = expanded D l t z := by
  have he := continue_row hd (hr.lorentz (Wedge.boost t)) (Wedge.precompose k t)
    (boost_packet t) hz (boost_tube t hz) (fun _ h => Wedge.phase_boost t h) l
  simpa only [boost_matrix,expanded] using he

end ChargeLimit.Rotation
