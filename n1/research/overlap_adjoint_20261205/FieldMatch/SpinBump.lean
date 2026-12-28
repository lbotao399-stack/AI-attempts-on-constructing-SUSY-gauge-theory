import SpinTestVector

/-! # Positive spin mollifiers of arbitrarily small support -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}

set_option maxHeartbeats 400000
open Metric Compose Matrix UniformGradient
open scoped MatrixGroups ContDiff
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul
open scoped Pointwise
variable {J : JointSpectrum H} {d e : ℝ} {x y : H}
    {T : SL2 → H ≃ₗᵢ[ℂ] H} {f : SpinGrid → ℝ} {c : ℝ → SL2}



theorem spin_bump {s : Set SL2} (hs : s ∈ 𝓝 (1:SL2)) :
    ∃ f : SpinGrid → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      (∀ x, 0 ≤ f x) ∧ spinGrid ⁻¹' tsupport f ⊆ s ∧
      (∫ g : SL2, f (spinGrid g) ∂Measure.haar) = 1 := by
  obtain ⟨V,hV,sub⟩ := spinGrid_nhds hs
  obtain ⟨r,hr,inc⟩ := nhds_basis_closedBall.mem_iff.mp hV
  let u : ContDiffBump (spinGrid 1) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let m := ∫ g : SL2, u (spinGrid g) ∂Measure.haar
  have hm : 0 < m := by
    exact (u.continuous.comp spinGrid_cont).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (spinGrid_compact u.hasCompactSupport) (fun _ => u.nonneg)
      (x := (1:SL2)) (u.pos_of_mem_ball (mem_ball_self u.rOut_pos)).ne'
  refine ⟨fun x => m⁻¹ * u x,contDiff_const.mul u.contDiff,?_,
    fun _ => mul_nonneg (inv_nonneg.mpr hm.le) u.nonneg,?_,?_⟩
  · exact (u.hasCompactSupport.smul_left (f := fun _ => m⁻¹))
  · intro g hg
    apply sub
    apply inc
    change spinGrid g ∈ closedBall _ u.rOut
    rw [← u.tsupport_eq]
    exact tsupport_smul_subset_right (fun _ => m⁻¹) u hg
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'

theorem spin_smear_error (strong : ∀ v, Continuous (fun h => T h v))
    (hf : Continuous f) (hk : HasCompactSupport f) (hn : ∀ x, 0 ≤ f x)
    (hu : (∫ g : SL2, f (spinGrid g) ∂Measure.haar) = 1) {r : ℝ}
    (he : ∀ g, spinGrid g ∈ tsupport f → ‖T g x - x‖ ≤ r) :
    ‖spinSmear T x f - x‖ ≤ r := by
  have hi : Integrable (fun g => f (spinGrid g)) (Measure.haar : Measure SL2) :=
    (hf.comp spinGrid_cont).integrable_of_hasCompactSupport (spinGrid_compact hk)
  have h : (∫ g : SL2, f (spinGrid g) • x ∂Measure.haar) = x := by
    rw [integral_smul_const,hu,one_smul]
  unfold spinSmear
  conv_lhs => arg 1; rhs; rw [← h]
  rw [← integral_sub (spinSmear_integrable strong x hf hk) (hi.smul_const x)]
  refine (norm_integral_le_of_norm_le (hi.mul_const r) ?_).trans ?_
  · filter_upwards with g
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (hn _)]
    by_cases p : f (spinGrid g) = 0
    · simp [p]
    exact mul_le_mul_of_nonneg_left (he g (subset_closure p)) (hn _)
  · rw [integral_mul_const,hu,one_mul]

#print axioms XuGap.EnergyUnits.spin_bump
#print axioms XuGap.EnergyUnits.spin_smear_error

end EnergyUnits
end XuGap
