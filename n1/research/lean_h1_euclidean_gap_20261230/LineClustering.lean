import LineMarginal

/-!
# Clustering along each fixed nonzero spacetime line

This includes lightlike translations. No uniformity in the direction
and no quantitative rate are claimed.
-/
noncomputable section
open MeasureTheory Filter Topology Set TopologicalSpace
open scoped InnerProductSpace
namespace XuGap

variable {H L ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H} [Group L] [TopologicalSpace L]
    [SeparableSpace L] (A : LorentzAction S L)

include A in
theorem LorentzAction.line_mixing {q : FourMomentum} (hq : q ≠ 0) (v w : H) :
    Tendsto (fun t : ℝ => ⟪v, S.U (t • q) w⟫_ℂ) (cocompact ℝ)
      (𝓝 ⟪v,S.cut 0 w⟫_ℂ) := by
  have d (x : H) : Tendsto (fun t : ℝ => ⟪x, (S.U (t • q) - S.cut 0) x⟫_ℂ)
      (cocompact ℝ) (𝓝 0) := by
    letI := S.line_finite q x
    simp_rw [S.line_integral]
    exact phase_decay _ (A.line_ac hq x)
  have z := mixed_decay (fun t : ℝ => S.U (t • q) - S.cut 0) d v w
  simp only [ContinuousLinearMap.sub_apply,inner_sub_right] at z
  simpa only [sub_add_cancel,zero_add] using z.add_const ⟪v,S.cut 0 w⟫_ℂ

variable [CompleteSpace H] (Z : ContinuumSector S L ι)

theorem ContinuumSector.line_cluster {q : FourMomentum} (hq : q ≠ 0) (v w : H) :
    let Ω := (Z.fields.vacuum : H)
    Tendsto (fun t : ℝ => ⟪v,S.U (t • q) w⟫_ℂ - ⟪Ω,w⟫_ℂ * ⟪v,Ω⟫_ℂ)
      (cocompact ℝ) (𝓝 0) := by
  have vac := S.vacuum_projection _ Z.fields.normalized Z.ground Z.unique
  simpa only [vac, inner_smul_right,sub_self] using
    (Z.action.line_mixing hq v w).sub_const ⟪v,S.cut 0 w⟫_ℂ

theorem ContinuumSector.line_words {q : FourMomentum} (hq : q ≠ 0) (l r : List (Z.fields.fields univ)) :
    let Ω := (Z.fields.vacuum : H)
    let v := (Z.fields.word l : H)
    let w := (Z.fields.word r : H)
    Tendsto (fun t : ℝ => ⟪v,S.U (t • q) w⟫_ℂ - ⟪Ω,w⟫_ℂ * ⟪v,Ω⟫_ℂ)
      (cocompact ℝ) (𝓝 0) :=
  Z.line_cluster hq _ _

#print axioms XuGap.LorentzAction.line_mixing
#print axioms XuGap.ContinuumSector.line_cluster
#print axioms XuGap.ContinuumSector.line_words
end XuGap
