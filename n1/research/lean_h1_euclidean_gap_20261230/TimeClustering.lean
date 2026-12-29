import TimeMarginal
import TimePolarization
import PhaseDecay

/-!
# Continuous real-time clustering in the same Lorentz sector

The limit is in matrix elements as the absolute time tends to infinity.
At no step is strict contraction of the Euclidean step assumed.
-/
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open scoped InnerProductSpace
namespace XuGap

variable {H L ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [Group L] [TopologicalSpace L]
    [SeparableSpace L] (A : LorentzAction S L)

include A in
theorem LorentzAction.time_mixing (v w : H) :
    Tendsto (fun t : ℝ => ⟪v, S.U (t,0) w⟫_ℂ) (cocompact ℝ)
      (𝓝 ⟪v,S.cut 0 w⟫_ℂ) := by
  have d (x : H) : Tendsto (fun t : ℝ => ⟪x, (S.U (t,0) - S.cut 0) x⟫_ℂ)
      (cocompact ℝ) (𝓝 0) := by
    letI := S.energy_finite x
    simp_rw [S.time_integral]
    exact phase_decay _ (A.energy_ac x)
  have z := mixed_decay (fun t : ℝ => S.U (t,0) - S.cut 0) d v w
  simp only [ContinuousLinearMap.sub_apply,inner_sub_right] at z
  simpa only [sub_add_cancel,zero_add] using z.add_const ⟪v,S.cut 0 w⟫_ℂ

variable [CompleteSpace H] (Z : ContinuumSector S L ι)

theorem ContinuumSector.real_time_cluster (v w : H) :
    let Ω := (Z.fields.vacuum : H)
    Tendsto (fun t : ℝ => ⟪v,S.U (t,0) w⟫_ℂ - ⟪Ω,w⟫_ℂ * ⟪v,Ω⟫_ℂ)
      (cocompact ℝ) (𝓝 0) := by
  have vac := S.vacuum_projection _ Z.fields.normalized Z.ground Z.unique
  simpa only [vac, inner_smul_right,sub_self] using
    (Z.action.time_mixing v w).sub_const ⟪v,S.cut 0 w⟫_ℂ

theorem ContinuumSector.word_cluster (l r : List (Z.fields.fields univ)) :
    let Ω := (Z.fields.vacuum : H)
    let v := (Z.fields.word l : H)
    let w := (Z.fields.word r : H)
    Tendsto (fun t : ℝ => ⟪v,S.U (t,0) w⟫_ℂ - ⟪Ω,w⟫_ℂ * ⟪v,Ω⟫_ℂ)
      (cocompact ℝ) (𝓝 0) :=
  Z.real_time_cluster _ _

#print axioms XuGap.LorentzAction.time_mixing
#print axioms XuGap.ContinuumSector.real_time_cluster
#print axioms XuGap.ContinuumSector.word_cluster
end XuGap
