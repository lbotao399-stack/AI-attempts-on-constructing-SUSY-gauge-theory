import VacuumTests.Uniform

/-! A single bump works simultaneously for an entire finite dimensional space of vacuum columns. The bound remains relative to the signal even at exact cancellations. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.VacuumTests

set_option maxHeartbeats 600000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {Λ ι : Type} [Group Λ] [TopologicalSpace Λ]
    {Z : ContinuumSector J Λ ι}

open NativeSchwartz
variable (Z : ContinuumSector J Λ ι) (E : Submodule ℂ H) [FiniteDimensional ℂ E]

theorem panel_error {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ c : ι →₀ ℂ, state Z c ∈ E →
      ‖measured Z (localSample 0 n) c - state Z c‖ ≤ δ * ‖state Z c‖ := by
  obtain ⟨O,hO,ho,hz⟩ := _root_.mem_nhds_iff.mp (relative_move J E hδ)
  filter_upwards [small_support ho hz] with n hn
  intro c hc
  let b := localBump 0 n
  let x := state Z c
  have hi : Integrable (fun z => b.normed volume z • J.move z x) :=
    ((b.contDiff_normed (n := ⊤)).continuous.smul (J.move_strong x)).integrable_of_hasCompactSupport
      b.hasCompactSupport_normed.smul_right
  have hs : measured Z (localSample 0 n) c - x =
      ∫ z, b.normed volume z • (J.move z x - x) := by
    simp only [smul_sub]
    rw [integral_sub hi (b.integrable_normed.smul_const _),b.integral_normed_smul,at_origin]
  rw [hs]
  refine (norm_integral_le_of_norm_le (b.integrable_normed.mul_const (δ * ‖x‖)) ?_).trans ?_
  · filter_upwards with z
    rw [norm_smul,Real.norm_of_nonneg (b.nonneg_normed _)]
    by_cases hz' : b.normed volume z = 0
    · simp [hz']
    have hmem : z ∈ Function.support (localSample 0 n) :=
      fun e => hz' (Complex.ofReal_eq_zero.mp e)
    exact mul_le_mul_of_nonneg_left (hO (hn (subset_tsupport _ hmem)) x hc)
      (b.nonneg_normed _)
  · rw [integral_mul_const,b.integral_normed,one_mul]

theorem panel_detect :
    ∀ᶠ n in atTop, ∀ c : ι →₀ ℂ, state Z c ∈ E →
      (measured Z (localSample 0 n) c = 0 ↔ ∀ a b, labelValue Z a b c = 0) := by
  filter_upwards [panel_error Z E (show 0 < (1/2:ℝ) by norm_num)] with n hn
  intro c hc
  rw [← state_kernel]
  constructor
  · intro h
    have e := hn c hc
    rw [h,zero_sub,norm_neg] at e
    exact norm_le_zero_iff.mp (by linarith)
  intro h
  simp [measured,zero_smear Z h (localSample_compact 0 n)]

theorem actual_vacuum_detect :
    ∀ᶠ n in atTop, ∀ c : ι →₀ ℂ, state Z c ∈ E →
      (smear Z (localSample 0 n) c Z.fields.vacuum = 0 ↔ ∀ a b, labelValue Z a b c = 0) := by
  filter_upwards [panel_detect Z E] with n hn
  intro c hc
  constructor
  · intro h
    apply (hn c hc).mp
    simp [measured,h]
  intro h
  rw [zero_smear Z ((state_kernel Z c).mpr h) (localSample_compact _ _),LinearMap.zero_apply]

#print axioms XuGap.VacuumTests.panel_error
#print axioms XuGap.VacuumTests.panel_detect
#print axioms XuGap.VacuumTests.actual_vacuum_detect

end XuGap.VacuumTests
