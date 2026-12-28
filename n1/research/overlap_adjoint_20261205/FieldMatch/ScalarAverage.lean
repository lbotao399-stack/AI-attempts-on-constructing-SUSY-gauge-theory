import ChiralFactor
import ChartIntegral

/-!
# The scalar coefficient on the same compact fields

Both legs use the given real test integral. The product is on the smooth core.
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

theorem vacuum_move (same : q.physical = Z.fields.susy) (t : Spacetime) :
    m.move t Z.fields.vacuum = Z.fields.vacuum := by
  obtain ⟨w,rfl⟩ := coordinates.surjective t
  apply Subtype.ext
  change m.U (coordinates w) Z.fields.vacuum = (Z.fields.vacuum:H)
  rw [translation_match q same]
  exact J.fixed_of_ground Z.ground _

theorem scalar_average (same : q.physical = Z.fields.susy)
    (split : splitTests C encode) (scalar : PointScalar F φ) (f : hookTests.compact) :
    ⟪Z.fields.vacuum,(F.fz (encode f)).scalar Z.fields.vacuum⟫_ℂ =
      (∫ t, (hookTests.val f t : ℂ)) * C.point φ Z.fields.vacuum Z.fields.vacuum := by
  have hf : HasCompactSupport (Hook.S.val f) := f.property
  have h := tested_integral q same split hf φ Z.fields.vacuum Z.fields.vacuum
  rw [tested_same,scalar.scalar,show F.smear (encode f) true φ = 0 from scalar.even _,add_zero] at h
  rw [h,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with t
  rw [vacuum_move q same]
  rfl

theorem scalar_product (same : q.physical = Z.fields.susy)
    (split : splitTests C encode) (scalar : PointScalar F φ) (f h : hookTests.compact) :
    ⟪Z.fields.vacuum,F.smear (encode f) false φ (F.smear (encode h) false φ
      Z.fields.vacuum)⟫_ℂ =
      (∫ t, (hookTests.val f t : ℂ)) * (∫ t, (hookTests.val h t : ℂ)) *
      (C.point φ Z.fields.vacuum Z.fields.vacuum)^2 := by
  rw [scalar.scalar,scalar.scalar,fz_factor Z,scalar_average q same split scalar f,
    scalar_average q same split scalar h]
  ring

#print axioms XuGap.EnergyUnits.vacuum_move
#print axioms XuGap.EnergyUnits.scalar_average
#print axioms XuGap.EnergyUnits.scalar_product
end EnergyUnits
end XuGap
