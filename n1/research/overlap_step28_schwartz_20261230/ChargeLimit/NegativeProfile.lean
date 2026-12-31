import ChargeLimit.HalfCone

/-! The Fourier-Laplace profile made from a compact Euclidean
insertion strictly before the reflection plane. The same profile
will be used for every sector and at every dilation. -/
noncomputable section
open Paper Filter MeasureTheory SchwartzKernel
open scoped ContDiff Topology
namespace ChargeLimit.Tubes
open Physical

structure Before (g : Test) : Prop where
  compact : HasCompactSupport (⇑g)
  time : ∀ x ∈ tsupport g, x 3 < 0

variable {g : Test}

def dampedWave (x : X) : Test :=
  if hx : x 3 < 0 then
    dampedTest coneFilter_growth (phaseForm x)
      (cone_damped (height_positive hx) le_rfl le_rfl) (half_pos (height_positive hx))
  else 0

lemma dampedWave_apply {x : X} (hx : x 3 < 0) (p : X) :
    dampedWave x p = coneFilter p * Complex.exp (singlePhase x p) := by
  rw [dampedWave,dif_pos hx,← phaseForm_apply]
  rfl

namespace Before
variable (h : Before g)
include h

lemma weighted (x p : X) : (g x • dampedWave x) p =
    g x * (coneFilter p * Complex.exp (singlePhase x p)) := by
  rw [smul_apply,smul_eq_mul]
  by_cases hx : x ∈ tsupport g
  · rw [dampedWave_apply (h.time _ hx)]
  rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,zero_mul]

lemma slab : ∃ b B, 0 < b ∧ ∀ x ∈ tsupport g, b ≤ height x ∧ height x ≤ B := by
  have hc : Continuous height := by unfold height; fun_prop
  by_cases hn : (tsupport g).Nonempty
  · obtain ⟨y,hy,hl⟩ := h.compact.isCompact.exists_isMinOn hn hc.continuousOn
    obtain ⟨z,_,hu⟩ := h.compact.isCompact.exists_isMaxOn hn hc.continuousOn
    exact ⟨_,_,height_positive (h.time _ hy),fun _ hx => ⟨hl hx,hu hx⟩⟩
  exact ⟨1,1,one_pos,fun x hx => (hn ⟨x,hx⟩).elim⟩

lemma bound (k n : ℕ) : ∃ M : ℝ, ∀ x ∈ tsupport g, ∀ p : X,
    ‖p‖^k * ‖iteratedFDeriv ℝ n (dampedWave x) p‖ ≤ M := by
  obtain ⟨b,B,hb,hh⟩ := h.slab
  obtain ⟨R,hR⟩ := h.compact.isCompact.exists_bound_of_continuousOn phaseForm_continuous.continuousOn
  obtain ⟨M,hM⟩ := uniform_schwartz coneFilter_growth (5*B/2) (half_pos hb) (le_max_left 1 R) k n
  refine ⟨M,fun x hx p => ?_⟩
  have he : ⇑(dampedWave x) = fun ξ => coneFilter ξ * Complex.exp (phaseForm x ξ) := by
    funext ξ
    rw [phaseForm_apply,dampedWave_apply (h.time x hx)]
  rw [he]
  exact hM _ ((hR x hx).trans (le_max_right _ _)) (cone_damped hb (hh x hx).1 (hh x hx).2) p

lemma integrable : IntegrableTests (fun x => g x • dampedWave x) volume := by
  constructor
  · intro n p
    let Γ (a : X × X) := g a.1 * (coneFilter a.2 * Complex.exp (singlePhase a.1 a.2))
    have hc : ContDiff ℝ ∞ Γ := ((g.smooth ⊤).comp contDiff_fst).mul
      ((coneFilter_growth.1.comp contDiff_snd).mul phase_contDiff.cexp)
    have he (x : X) : ⇑(g x • dampedWave x) = fun ξ => Γ (x,ξ) := funext (h.weighted x)
    simp only [he]
    exact ((slice_continuous Γ hc n).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  intro k n
  obtain ⟨M,hM⟩ := h.bound k n
  refine ⟨_,(g.continuous.integrable_of_hasCompactSupport h.compact).norm.mul_const M,
    fun x p => ?_⟩
  change ‖p‖^k * ‖iteratedFDeriv ℝ n (fun ξ => g x • dampedWave x ξ) p‖ ≤ ‖g x‖ * M
  rw [iteratedFDeriv_const_smul_apply' ((dampedWave x).smooth n).contDiffAt,norm_smul,
    mul_left_comm]
  by_cases hx : x ∈ tsupport g
  · exact mul_le_mul_of_nonneg_left (hM _ hx p) (norm_nonneg _)
  simp [image_eq_zero_of_notMem_tsupport hx]

def profile (h : Before g) : Test := h.integrable.integral

lemma profile_apply (p : X) :
    h.profile p = ∫ x, g x * (coneFilter p * Complex.exp (singlePhase x p)) := by
  rw [profile,IntegrableTests.integral_apply]
  simp_rw [h.weighted]

end Before
end ChargeLimit.Tubes
