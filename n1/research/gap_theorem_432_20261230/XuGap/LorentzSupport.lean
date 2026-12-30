import XuGap.LastStep
import XuGap.TranslationWaves

/-!
# Covariance of the spectrum and the longitudinal boost used in §7

Covariance is required at the level of the spectral calculus. We
derive it for the translation group and for the support of all vector
measures. No timelike restriction is made in the boost computation.
-/

noncomputable section

open MeasureTheory Filter Set Topology

open scoped InnerProductSpace ENNReal

namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def spectralEvent (s : Set FourMomentum) (p : FourMomentum) : ℂ :=
  s.indicator (fun _ => 1) p

theorem spectralEvent_bounded {s : Set FourMomentum} (hs : MeasurableSet s) :
    BoundedSymbol (spectralEvent s) := by
  refine ⟨measurable_const.indicator hs,1,fun p => ?_⟩
  by_cases h : p ∈ s <;> simp [spectralEvent,h]

theorem JointSpectrum.event (S : JointSpectrum H) {s : Set FourMomentum}
    (hs : MeasurableSet s) (x : H) :
    S.μ x s = ENNReal.ofReal (‖S.read (spectralEvent s) x‖^2) := by
  letI := S.finite x
  have h : (fun p => ‖spectralEvent s p‖^2) = s.indicator (fun _ => (1 : ℝ)) := by
    funext p
    by_cases hp : p ∈ s <;> simp [spectralEvent,hp]
  rw [S.square (spectralEvent_bounded hs),h,integral_indicator hs,setIntegral_const,
    smul_eq_mul,mul_one,ofReal_measureReal]

/-- A unitary implementer of a change of momentum variables. -/
structure SpectralMotion (S : JointSpectrum H) (g : FourMomentum → FourMomentum) where
  W : H ≃ₗᵢ[ℂ] H
  continuous : Continuous g
  implement : ∀ f, BoundedSymbol f → ∀ v, S.read f (W v) = W (S.read (f ∘ g) v)

variable {S : JointSpectrum H} {g : FourMomentum → FourMomentum}

theorem SpectralMotion.push (a : SpectralMotion S g) {s : Set FourMomentum}
    (hs : MeasurableSet s) (x : H) :
    S.μ (a.W x) s = S.μ x (g ⁻¹' s) := by
  have h : spectralEvent s ∘ g = spectralEvent (g ⁻¹' s) := by
    funext p
    by_cases hp : g p ∈ s <;> simp [spectralEvent,hp]
  rw [S.event hs, S.event (hs.preimage a.continuous.measurable),
    a.implement _ (spectralEvent_bounded hs), a.W.norm_map,h]

theorem SpectralMotion.support (a : SpectralMotion S g) {p : FourMomentum}
    (hp : p ∈ jointSupport S.μ) : g p ∈ jointSupport S.μ := by
  intro V hV h
  obtain ⟨v,hv⟩ := hp _ (hV.preimage a.continuous) h
  exact ⟨a.W v,by rwa [a.push hV.measurableSet]⟩

theorem SpectralMotion.conjugate (a : SpectralMotion S g) {x y : FourMomentum}
    (h : ∀ p, translationWave x (g p) = translationWave y p) (v : H) :
    S.U x (a.W v) = a.W (S.U y v) := by
  unfold JointSpectrum.U
  rw [a.implement _ (translationWave_bounded _),
    show translationWave x ∘ g = translationWave y from funext h]

def spatialTurn (R : Spatial ≃ₗᵢ[ℝ] Spatial) (p : FourMomentum) : FourMomentum :=
  (p.1,R p.2)

theorem spatialTurn_wave (R : Spatial ≃ₗᵢ[ℝ] Spatial) (x p : FourMomentum) :
    translationWave x (spatialTurn R p) = translationWave (spatialTurn R.symm x) p := by
  have h := R.inner_map_map (R.symm x.2) p.2
  rw [R.apply_symm_apply] at h
  simp only [translationWave,spatialTurn,h]

def rapidityMap (n : Spatial) (u : ℝ) (p : FourMomentum) : FourMomentum :=
  let l := ⟪p.2,n⟫_ℝ
  let a := u*(p.1-l)
  let b := (p.1+l)/u
  ((a+b)/2, p.2 + ((b-a)/2-l) • n)

theorem spatial_axis (p : Spatial) : ∃ n : Spatial, ‖n‖ = 1 ∧ ⟪p,n⟫_ℝ = ‖p‖ := by
  by_cases h : p = 0
  · exact ⟨EuclideanSpace.single (0 : Fin 3) 1, by simp, by simp [h]⟩
  · have hp := norm_ne_zero_iff.mpr h
    refine ⟨‖p‖⁻¹ • p, ?_, ?_⟩
    · rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hp]
    · rw [real_inner_smul_right,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ hp]

theorem JointSpectrum.longitudinal (S : JointSpectrum H)
    (a : ∀ n : Spatial, ‖n‖ = 1 → ∀ u : ℝ, 0 < u →
      Nonempty (SpectralMotion S (rapidityMap n u)))
    (p : FourMomentum) (hp : p ∈ jointSupport S.μ) (u : ℝ) (hu : 0 < u) :
    ∃ q ∈ jointSupport S.μ, q.1 = (u * (p.1 - ‖p.2‖) + (p.1 + ‖p.2‖)/u)/2 := by
  obtain ⟨n,hn,he⟩ := spatial_axis p.2
  obtain ⟨W⟩ := a n hn u hu
  exact ⟨_,W.support hp,by simp [rapidityMap,he]⟩

theorem JointSpectrum.mass_from_zero (S : JointSpectrum H)
    (a : ∀ n : Spatial, ‖n‖ = 1 → ∀ u : ℝ, 0 < u →
      Nonempty (SpectralMotion S (rapidityMap n u)))
    {d : ℝ} (hd : 0 < d) (hz : S.HP d = 0) :
    ∀ p ∈ jointSupport S.μ, p = 0 ∨ d^2 ≤ p.1^2 - ‖p.2‖^2 :=
  sector_invariant_mass S.μ S.HP (fun e _ => S.spectral e)
    S.support_future (S.longitudinal a) hd hz

end XuGap
