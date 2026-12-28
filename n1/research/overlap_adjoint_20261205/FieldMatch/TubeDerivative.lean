import TubeRemainder

/-! # Complex Fréchet derivative of a damped spectral multiplier -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5400

open Metric Compose UniformGradient
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} {d e r k : ℝ}
    {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {G ι : Type} [Group G] [TopologicalSpace G]
    {Z₀ : ContinuumSector J G ι} {F : PointMultiplet Z₀.fields.susy V τ}
    {C : MultipletChart Z₀ F} {x y : H}


open Asymptotics
variable {s : Set FourMomentum} {z : Tube}

omit [CompleteSpace H] in
theorem tube_differentiable (J : JointSpectrum H) (hs : MeasurableSet s)
    (a : tubeDamped s z k r) (hr : 0 < r) :
    DifferentiableAt ℂ (fun w => J.read (tubeSymbol s w)) z := by
  let A : Tube →ₗ[ℂ] Op H := {
    toFun w := J.read (fun p => w p * tubeSymbol s z p)
    map_add' := by
      intro v w
      simp only [ContinuousLinearMap.add_apply,add_mul]
      exact J.read_addition (tube_slope_bounded hs a hr v) (tube_slope_bounded hs a hr w)
    map_smul' := by
      intro c v
      simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,mul_assoc,RingHom.id_apply]
      exact J.scale _ (tube_slope_bounded hs a hr v) }
  letI : FiniteDimensional ℂ Tube := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  refine ⟨A.toContinuousLinearMap,?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,isLittleO_iff]
  intro ε hε
  let M := 3 * (Real.exp k * (2/(r/2)^2))
  have h : ∀ᶠ w : Tube in 𝓝 0, ‖w‖ * M < ε :=
    (continuous_id.norm.mul continuous_const).continuousAt.eventually
      (gt_mem_nhds (by simpa using hε))
  filter_upwards [ball_mem_nhds (0:Tube) (half_pos hr),h] with w hw hm
  rw [mem_ball,dist_zero_right] at hw
  refine (tube_read_error J hs a hr hw.le).trans ?_
  change ‖w‖^2 * M ≤ ε * ‖w‖
  rw [sq,mul_assoc,mul_comm]
  exact mul_le_mul_of_nonneg_right hm.le (norm_nonneg w)

#print axioms XuGap.EnergyUnits.tube_differentiable

end EnergyUnits
end XuGap
