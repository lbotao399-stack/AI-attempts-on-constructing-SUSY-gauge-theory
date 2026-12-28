import SpectralScalar
import ScalarConstant

/-!
# The two physical point blocks at every energy cut

No localization rate or positive mass threshold is assumed.
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient
open Continuum (PointFamily Motion Generators Sector Charges hookTests)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)
    {encode : Hook.S → τ} {e : ℝ}
    {φ : V}

theorem point_closed (C : MultipletChart Z F) (scalar : PointScalar F φ) (he : 0 ≤ e) :
    let A := C.full φ e
    let u := ContinuousLinearMap.adjoint A Z.fields.vacuum
    let w := Z.energy.core he (A Z.fields.vacuum)
    (∀ i x, ⟪u,(Z.fields.susy.bar i x : H)⟫_ℂ = 0) ∧
    (∀ i, Z.fields.susy.bar i w = 0) ∧ (w:H) = A Z.fields.vacuum := by
  intro A u w
  have h : J.cut e * A * J.cut e = A := point_supported C φ e
  have r : J.cut e * A = A := by
    calc J.cut e * A = J.cut e * (J.cut e * A * J.cut e) := congrArg (J.cut e * ·) h.symm
      _ = A := by rw [← mul_assoc,← mul_assoc,show J.cut e * J.cut e = J.cut e from
                    ContinuousLinearMap.ext (Z.energy.idem e he),h]
  have l : A * J.cut e = A := by rw [r] at h; exact h
  have ku : (Z.energy.core he u : H) = u := by
    change J.cut e u = u
    apply ext_inner_left ℂ
    intro x
    rw [← Z.energy.hermitian e he]
    unfold u
    rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.mul_apply,l]
  have core : Z.energy.core he Z.fields.vacuum = Z.fields.vacuum :=
    Subtype.ext (J.cut_ground Z.ground he)
  let B := fun i => Z.fields.susy.bandBar Z.energy i e
  have comm (i) : B i * A = A * B i := (scalar_commutes C scalar he i).eq
  have fix (i) : B i Z.fields.vacuum = 0 := by
    unfold B
    rw [Superalgebra.bandBar,dif_pos he]
    change (Z.fields.susy.bar i (Z.energy.core he Z.fields.vacuum) : H) = 0
    rw [core,(Z.vacuum_susy i).2,Submodule.coe_zero]
  have left (i) : ContinuousLinearMap.adjoint (B i) u = 0 := by
    apply ext_inner_left ℂ
    intro x
    unfold u
    rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.mul_apply,← comm,ContinuousLinearMap.mul_apply,
      ← ContinuousLinearMap.adjoint_inner_right]
    have c : ContinuousLinearMap.adjoint (B i) Z.fields.vacuum = 0 := by
      unfold B
      rw [Superalgebra.bandBar,dif_pos he,← Z.fields.susy.cut_adjoint,ContinuousLinearMap.adjoint_adjoint]
      change (Z.fields.susy.Q i (Z.energy.core he Z.fields.vacuum) : H) = 0
      rw [core,(Z.vacuum_susy i).1,Submodule.coe_zero]
    rw [c,inner_zero_right,inner_zero_right]
  refine ⟨?_,?_,DFunLike.congr_fun r (Z.fields.vacuum:H)⟩
  · intro i x
    have k := (Z.fields.susy.generatorBar Z.energy he i).left u x
    rw [left i,map_zero,inner_zero_left] at k
    change (0:ℂ) = ⟪(Z.energy.core he u:H),(Z.fields.susy.bar i x:H)⟫_ℂ at k
    rw [ku] at k
    exact k.symm
  intro i
  unfold w
  rw [← (Z.fields.susy.generatorBar Z.energy he i).right,← ContinuousLinearMap.mul_apply,
    comm,ContinuousLinearMap.mul_apply,fix,map_zero,map_zero]

theorem point_scalar_product (same : q.physical = Z.fields.susy)
    (C : MultipletChart Z F) (scalar : PointScalar F φ) (he : 0 ≤ e)
    {f : FourMomentum → ℂ} (hf : BoundedSymbol f) :
    ⟪(Z.fields.vacuum:H),C.full φ e (J.read f (C.full φ e Z.fields.vacuum))⟫_ℂ =
      f 0 * (C.point φ Z.fields.vacuum Z.fields.vacuum)^2 := by
  obtain ⟨hu,hw,hw'⟩ := point_closed C scalar he
  have a := spectral_factor (P := P) q same _ _ hu hw hf
  have b : ⟪(Z.fields.vacuum:H),C.full φ e Z.fields.vacuum⟫_ℂ =
      C.point φ Z.fields.vacuum Z.fields.vacuum := by
    have h := C.vacuum_entry he φ Z.fields.vacuum
    rw [show (J.input e).includeBand Z.fields.vacuum = Z.fields.vacuum from
      Subtype.ext (J.cut_ground Z.ground he)] at h
    exact h
  rw [hw',ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left,
    b,← pow_two] at a
  exact a

#print axioms XuGap.EnergyUnits.point_closed
#print axioms XuGap.EnergyUnits.point_scalar_product
end EnergyUnits
end XuGap
