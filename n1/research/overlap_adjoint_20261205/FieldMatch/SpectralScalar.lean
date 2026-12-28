import JointMeasure
import ChiralFactor
import XuGap.ChartActions
import XuGap.PointFirst

/-!
# Chiral factorization through every bounded spectral multiplier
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

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {L ι : Type} [Group L] [TopologicalSpace L] {J : JointSpectrum H}
    {Z : ContinuumSector J L ι}
    {s : Sector J.resolution.smooth} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} (q : Charges g P.grade)

theorem read_vacuum (Z : ContinuumSector J L ι)
    {f : FourMomentum → ℂ} (hf : BoundedSymbol f) :
    J.read f Z.fields.vacuum = f 0 • (Z.fields.vacuum:H) := by
  have h : J.read f * J.cut 0 = f 0 • J.cut 0 := by
    unfold JointSpectrum.cut
    rw [← J.mul hf (energySymbol_bounded 0),← J.scale _ (energySymbol_bounded 0)]
    apply J.congr (hf.product (energySymbol_bounded _))
    · exact (show BoundedSymbol (fun _ => f 0) from ⟨measurable_const,‖f 0‖,fun _ => le_rfl⟩).product (energySymbol_bounded 0)
    intro p hp
    by_cases h : p.1 ≤ 0
    · have pz : p = 0 := Prod.ext (by change p.1 = 0; linarith [norm_nonneg p.2])
        (norm_eq_zero.mp (le_antisymm (hp.trans h) (norm_nonneg _)))
      rw [pz]
    simp [energySymbol,h]
  have a := DFunLike.congr_fun h (Z.fields.vacuum:H)
  rwa [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,Z.ground] at a

theorem spectral_factor (same : q.physical = Z.fields.susy) (u : H) (w : J.resolution.smooth)
    (hu : ∀ i x, ⟪u,(Z.fields.susy.bar i x : H)⟫_ℂ = 0)
    (hw : ∀ i, Z.fields.susy.bar i w = 0)
    {f : FourMomentum → ℂ} (hf : BoundedSymbol f) :
    ⟪u,J.read f w⟫_ℂ =
      f 0 * (⟪u,(Z.fields.vacuum:H)⟫_ℂ * ⟪(Z.fields.vacuum:H),(w:H)⟫_ℂ) := by
  let b := ⟪(Z.fields.vacuum:H),(w:H)⟫_ℂ
  have a (x : Momentum) :
      ⟪u,J.move x ((w:H)-b • (Z.fields.vacuum:H))⟫_ℂ = 0 := by
    have k : J.move x Z.fields.vacuum = (Z.fields.vacuum:H) := J.fixed_of_ground Z.ground _
    rw [map_sub,map_smul,k,inner_sub_right,inner_smul_right,
      chiral_translation Z u w hu hw,chiral_factor Z u w hu hw]
    unfold b
    ring
  have h := spectral_orthogonal (P := P) q same _ _ a hf
  rw [map_sub,map_smul,read_vacuum Z hf,inner_sub_right,inner_smul_right,inner_smul_right,
    sub_eq_zero] at h
  rw [h]
  unfold b
  ring

variable {V τ : Type} [AddCommGroup V] [Module ℂ V] {φ : V}
    {F : PointMultiplet Z.fields.susy V τ} (C : MultipletChart Z F) {e : ℝ}

theorem scalar_commutes (scalar : PointScalar F φ) (he : 0 ≤ e) (i : Fin 2) :
    Commute (Z.fields.susy.bandBar Z.energy i e) (C.full φ e) := by
  have a := (C.actions he).bar i φ false
  change C.part true e (F.bar i φ) =
    rotatedAction (Z.fields.susy.bandBar Z.energy i e) false (C.part false e φ) at a
  rw [scalar.closed,map_zero,rotatedAction,LinearMap.smul_apply,gradedAction_even] at a
  rw [C.split,C.absent (show ∀ t, F.smear t true φ = 0 from scalar.even),add_zero]
  exact sub_eq_zero.mp ((smul_eq_zero.mp a.symm).resolve_left (Complex.exp_ne_zero _))

theorem point_supported (v : V) (e : ℝ) :
    J.cut e * C.full v e * J.cut e = C.full v e := by
  rw [C.split,mul_add,add_mul]
  exact congrArg₂ (· + ·) (physicalPoint_nested (Z.fields.form (C.label false v)) le_rfl 0)
    (physicalPoint_nested (Z.fields.form (C.label true v)) le_rfl 0)

#print axioms XuGap.EnergyUnits.read_vacuum
#print axioms XuGap.EnergyUnits.spectral_factor
#print axioms XuGap.EnergyUnits.scalar_commutes
#print axioms XuGap.EnergyUnits.point_supported
end EnergyUnits
end XuGap
