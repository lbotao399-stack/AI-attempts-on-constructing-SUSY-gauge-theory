import ActualOldNativeJointBasedFrameIFT432
import ActualOldNativeRawUniformThresholdSpec432
/-! Fixed finite ambient IFT branch radius chosen before any physical
volume or lattice/table, using the true based bank and log norm. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff
open Filter Topology
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "F"=>ActualOldBasedMatrixBank432 I
local notation "Z"=>FrameVec I

theorem actualOldNativeJointWeakRadius432 (ψ:F→Z)
    (hUniq:∀ᶠ p in 𝓝 (actualOldBasedFlatBank432 (I:=I),(0:Z)),
      actualOldBasedFrameY432 p.1 p.2=0↔ψ p.1=p.2)(δF:ℝ)(hδ:0<δF):
    ∃ε:ℝ,0<ε∧ε<δF∧ε≤actualOldNativeUniformDeltaF432∧
      ∀A:F,∀z:Z,‖A-actualOldBasedFlatBank432‖≤ε→
        ‖z‖≤3*actualOldNativeUniformLogBound432 ε→
        actualOldBasedFrameY432 A z=0→ψ A=z:=by
  obtain ⟨ρ,hρ,hB⟩:=Metric.eventually_nhds_iff.mp hUniq
  let C:ℝ:=3*(Real.pi/2)*(Real.pi/2+2)*12
  have hC:0≤C:=by dsimp [C];positivity
  let ε:=min (δF/2) (min actualOldNativeUniformDeltaF432 (ρ/(2*(1+C))))
  have hp:0<2*(1+C):=by linarith
  have he:0<ε:=lt_min (by positivity) (lt_min actualOldNativeUniformThresholdSpec432.2.1 (div_pos hρ hp))
  have hεδ:ε≤δF/2:=min_le_left _ _
  have hεu:ε≤actualOldNativeUniformDeltaF432:=(min_le_right _ _).trans (min_le_left _ _)
  have hερ:ε≤ρ/(2*(1+C)):=(min_le_right _ _).trans (min_le_right _ _)
  have hεr:ε<ρ:=by
    apply hερ.trans_lt
    apply (div_lt_iff₀ hp).2
    nlinarith
  have hεCr:C*ε<ρ:=by
    apply (mul_le_mul_of_nonneg_left hερ hC).trans_lt
    rw [←mul_div_assoc]
    apply (div_lt_iff₀ hp).2
    nlinarith
  refine ⟨ε,he,by linarith,hεu,?_⟩
  intro A z hA hz hy
  have hCeq:3*actualOldNativeUniformLogBound432 ε=C*ε:=by unfold actualOldNativeUniformLogBound432 C;ring
  rw [hCeq] at hz
  have hDist:dist (A,z) (actualOldBasedFlatBank432,0)<ρ:=by
    rw [Prod.dist_eq,max_lt_iff,dist_eq_norm,dist_zero_right]
    exact ⟨hA.trans_lt hεr,hz.trans_lt hεCr⟩
  exact (hB hDist).mp hy
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeJointWeakRadius432
