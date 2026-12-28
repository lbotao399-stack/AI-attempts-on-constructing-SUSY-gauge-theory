import TubeVelocity

/-! # Exact infinitesimal rotations and boosts from the two by two matrices -/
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



open Matrix
open scoped MatrixGroups ContDiff
attribute [local instance] spinTopology spinSpace spinT2 spinCompact
  spinCountable spinContinuous spinBorel spinMeasMul

variable [MeasurableSpace G] {B₀ : SpinKinematics Z₀.action}
    {R₀ : SpinSlots 1 5 →ₗ[ℂ] V} {T : SL2 → H ≃ₗᵢ[ℂ] H} {h : SL2} {g : G}

theorem spin_velocity_values (a b c : ℂ) (v : Momentum) :
    coordinates (spinVelocity (spinSlope a b c) v) =
      ![2*a.re*v 3 + (b.re+c.re)*v 1 + (c.im-b.im)*v 2,
        (b.re+c.re)*v 0 + (b.re-c.re)*v 3 - 2*a.im*v 2,
        (c.im-b.im)*v 0 - (b.im+c.im)*v 3 + 2*a.im*v 1,
        2*a.re*v 0 + (c.re-b.re)*v 1 + (b.im+c.im)*v 2] := by
  change coordinates (coordinates.symm (Compose.cartesian
    ((spinSlope a b c : Mat2)ᴴ * pauli (coordinates v) +
      pauli (coordinates v) * spinBlock (spinSlope a b c)))) = _
  rw [coordinates.apply_symm_apply]
  have hc (j : Fin 4) : coordinates v j = v j := rfl
  funext i
  fin_cases i <;>
    simp [Compose.cartesian,pauli,spinBlock,spinSlope,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.conjTranspose_apply,Complex.star_def,Complex.mul_re,Complex.mul_im,hc] <;> ring

theorem tube_pair_sum (v : Momentum) (p : FourMomentum) :
    tubePair v p = (v 0 : ℂ) * (jointVector p 0 : ℂ) + (v 1 : ℂ) * (jointVector p 1 : ℂ) +
      (v 2 : ℂ) * (jointVector p 2 : ℂ) + (v 3 : ℂ) * (jointVector p 3 : ℂ) := by
  simp only [tube_pair_value,PiLp.inner_apply,Fin.sum_univ_four,RCLike.inner_apply,conj_trivial]
  push_cast
  ring

theorem tube_pair_spin (a b c : ℂ) (v : Momentum) (p : FourMomentum) :
    tubePair (spinVelocity (spinSlope a b c) v) p =
      (↑(2*a.re*v 3 + (b.re+c.re)*v 1 + (c.im-b.im)*v 2) : ℂ) * jointVector p 0 +
      ↑((b.re+c.re)*v 0 + (b.re-c.re)*v 3 - 2*a.im*v 2) * jointVector p 1 +
      ↑((c.im-b.im)*v 0 - (b.im+c.im)*v 3 + 2*a.im*v 1) * jointVector p 2 +
      ↑(2*a.re*v 0 + (c.re-b.re)*v 1 + (b.im+c.im)*v 2) * jointVector p 3 := by
  have h (j : Fin 4) :
      spinVelocity (spinSlope a b c) v j = coordinates (spinVelocity (spinSlope a b c) v) j := rfl
  rw [tube_pair_sum,h,h,h,h,spin_velocity_values]
  rfl

#print axioms XuGap.EnergyUnits.spin_velocity_values
#print axioms XuGap.EnergyUnits.tube_pair_sum
#print axioms XuGap.EnergyUnits.tube_pair_spin

end EnergyUnits
end XuGap
