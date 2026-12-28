import D4Bridge.FutureMesh
import D4Bridge.Rescale

/-!
# The physical transfer calculation for the native input pair

The auxiliary cut is at 2E. We halve both frequencies and use the
positive translation on the output, the negative one on the input.
Finite approximants come from the original joint spectral calculus.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : JointSpectrum H)

/-- The cut wave used on each side of an actual two-sided compression. -/
def wave (b r : ℝ) (x : Momentum) : H →L[ℂ] H :=
  S.U (splitPosition (r • x)) * S.cut b

private theorem resolve_wave {b : ℝ} (hb : 0 ≤ b) (r : ℝ) {K : Set Momentum}
    (h : ∀ p : FourMomentum, ‖p.2‖ ≤ p.1 → p.1 ≤ b → r • jointVector p ∈ K) :
    ∃ U : ℕ → Momentum → H →L[ℂ] H,
      (∀ x, Tendsto (fun n => U n x) atTop (𝓝 (wave S b r x))) ∧
      (∀ n x, ‖U n x‖ ≤ 1) ∧
      ∀ n, ∃ (m : ℕ) (p : Fin m → Momentum) (P : Fin m → H →L[ℂ] H),
        (∀ i, p i ∈ K) ∧ ∀ x, U n x = ∑ i, offsetPhase (p i) x • P i := by
  classical
  obtain ⟨q,hq,lim⟩ := future_mesh S hb
  refine ⟨fun n x => S.stepWave (q n) b (r • x), fun x => lim _,
    fun n x => S.step_contract _ _ _,fun n => ?_⟩
  let t := (Fintype.equivFin (q n).range).symm
  refine ⟨_,fun i => r • jointVector (t i), fun i => S.read (cellSymbol (q n) b (t i)),?_,?_⟩
  · intro i
    obtain ⟨p,hp⟩ := SimpleFunc.mem_range.mp (t i).property
    have hm := hq n p
    rw [hp] at hm
    exact h _ hm.1 hm.2
  · intro x
    dsimp only
    rw [S.step_expand]
    simp_rw [scaled_phase]
    exact (Equiv.sum_comp t (fun i : (q n).range =>
      translationWave (splitPosition (r • x)) i • S.read (cellSymbol (q n) b i))).symm

private theorem scaled_future {r : ℝ} (hr : 0 ≤ r) {p : FourMomentum} (h : ‖p.2‖ ≤ p.1) :
    ‖r • jointVector p - ⟪axis 0,r • jointVector p⟫_ℝ • axis 0‖ ≤
      ⟪axis 0,r • jointVector p⟫_ℝ := by
  rw [real_inner_smul_right, mul_smul, ← smul_sub, norm_smul,
    Real.norm_of_nonneg hr, (future_position p).2, (future_position p).1]
  exact mul_le_mul_of_nonneg_left h hr

variable [CompleteSpace H]

/-- The output cut may have any finite size. No bound on its ratio to E is used. -/
theorem half_transfer (E : ℝ) (hE : 0 < E) (b : ℝ) (hb : 0 ≤ b)
    (D : H →L[ℂ] H) (h : 𝓢(Momentum, ℂ))
    (hc : HasCompactSupport (𝓕 (⇑h)))
    (hm : ∀ k : Momentum, ‖k - ⟪axis 0,k⟫_ℝ • axis 0‖ ≤ ⟪axis 0,k⟫_ℝ + 2 →
      (-(2*Real.pi)⁻¹) • k ∉ tsupport (𝓕 (⇑h))) :
    (∫ x, h x • (wave S b (E*2)⁻¹ x * D * wave S (E*2) (-(E*2)⁻¹) x)) = 0 := by
  refine D4.off_cone_block (e := axis 0) (f := h) ⟨hc,hm⟩ ?_ ?_ D
  · apply resolve_wave S hb
    intro p hp _
    exact scaled_future (by positivity) hp
  · apply resolve_wave S (by positivity : 0 ≤ E*2)
    intro p hp he
    rw [neg_smul]
    refine ⟨?_,?_⟩
    · rw [neg_neg]
      exact scaled_future (by positivity) hp
    · rw [neg_neg, real_inner_smul_right, (future_position p).1]
      exact (inv_mul_le_iff₀ (by positivity : 0 < E*2)).mpr (by simpa using he)

/-- The physical test uses the actual 1/E translations and the original
input at 2E. The Jacobian is taken once, on the test integral. -/
theorem transfer_zero (E : ℝ) (hE : 0 < E) (b : ℝ) (hb : 0 ≤ b)
    (D : H →L[ℂ] H) (h : 𝓢(Momentum, ℂ))
    (hc : HasCompactSupport (𝓕 (⇑h)))
    (hm : ∀ k : Momentum, ‖k - ⟪axis 0,k⟫_ℝ • axis 0‖ ≤ ⟪axis 0,k⟫_ℝ + 2 →
      (-(2*Real.pi)⁻¹) • k ∉ tsupport (𝓕 (⇑h))) :
    (∫ x, squeeze h x • (wave S b E⁻¹ x * D * wave S (E*2) (-E⁻¹) x)) = 0 := by
  let F := fun x => h x • (wave S b (E*2)⁻¹ x * D * wave S (E*2) (-(E*2)⁻¹) x)
  have hh : (∫ x, F x) = 0 := half_transfer S E hE b hb D h hc hm
  have hs : (E*2)⁻¹ * 2 = E⁻¹ := by rw [mul_inv, mul_assoc, inv_mul_cancel₀ (by norm_num),mul_one]
  have hs' : -(E*2)⁻¹ * 2 = -E⁻¹ := by rw [neg_mul,hs]
  trans ∫ x : Momentum, F ((2:ℝ) • x)
  · apply integral_congr_ae
    filter_upwards with x
    simp only [F, squeeze_apply, wave,smul_smul,hs,hs']
  · rw [Measure.integral_comp_smul,hh,smul_zero]

/-- A single Schwartz test recovers every doubly low block. A frame
or plateau is never picked separately for different members of the sequence. -/
theorem unit_plateau :
    ∃ g : 𝓢(Momentum, ℂ), ∀ (S' : JointSpectrum H) (E : ℝ), 0 < E → ∀ D : H →L[ℂ] H,
      (∫ x, g x • (wave S' E E⁻¹ x * D * wave S' E (-E⁻¹) x)) =
        S'.cut E * D * S'.cut E := by
  obtain ⟨g,_,h⟩ := D4.plateau (H := H) (axis 0) time_axis_norm
  refine ⟨g,fun S' E hE D => ?_⟩
  have atZero (t : ℝ) : wave S' E t 0 = S'.cut E := by
    rw [wave,smul_zero,show splitPosition 0 = 0 from rfl,S'.U_zero,one_mul]
  refine (h (wave S' E E⁻¹) (wave S' E (-E⁻¹)) ?_ ?_ D).trans (by rw [atZero,atZero])
  · apply resolve_wave S' hE.le
    intro p hp he
    refine ⟨scaled_future (by positivity) hp,?_⟩
    rw [real_inner_smul_right,(future_position p).1]
    exact (inv_mul_le_iff₀ hE).mpr (by simpa using he)
  · apply resolve_wave S' hE.le
    intro p hp he
    rw [neg_smul]
    refine ⟨?_,?_⟩
    · rw [neg_neg]
      exact scaled_future (by positivity) hp
    · rw [neg_neg,real_inner_smul_right,(future_position p).1]
      exact (inv_mul_le_iff₀ hE).mpr (by simpa using he)

#print axioms XuGap.NativeSchwartz.wave
#print axioms XuGap.NativeSchwartz.unit_plateau
#print axioms XuGap.NativeSchwartz.half_transfer
#print axioms XuGap.NativeSchwartz.transfer_zero

end XuGap.NativeSchwartz
