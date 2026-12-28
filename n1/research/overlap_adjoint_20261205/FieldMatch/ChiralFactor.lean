import ChiralMotion

/-!
# Exact vacuum factorization without a positive threshold

The real convex hull of a centered translation orbit contains zero in its closure.
The two scalar insertions are on the common smooth domain.
-/
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate Matrix MatrixGroups
namespace XuGap
namespace EnergyUnits
open Compose UniformGradient

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5500

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {L ι : Type} [Group L] [TopologicalSpace L]
  {J : JointSpectrum H} (Z : ContinuumSector J L ι)

theorem orbit_factor (u w : H)
    (h : ∀ x, ⟪u,J.move x w⟫_ℂ = ⟪u,w⟫_ℂ) :
    ⟪u,w⟫_ℂ = ⟪u,(Z.fields.vacuum:H)⟫_ℂ * ⟪(Z.fields.vacuum:H),w⟫_ℂ := by
  let T := Z.translations
  have norm : ‖T.vac‖ = 1 := Z.fields.normalized
  let z := ⟪T.vac,w⟫_ℂ
  have centered : ⟪T.vac,w-z • T.vac⟫_ℂ = 0 := by
    rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,norm]
    simp [z]
  have a : ‖⟪u,w⟫_ℂ - z * ⟪u,T.vac⟫_ℂ‖ ≤ 0 := by
    apply T.far_constant (w := u) centered (fun _ => 0)
    intro x
    apply Eventually.of_forall
    intro n
    have fixed : T.U x T.vac = T.vac := J.fixed_of_ground Z.ground _
    have shift : ⟪u,T.U x w⟫_ℂ = ⟪u,w⟫_ℂ := h x
    rw [zero_add,map_sub,map_smul,fixed,inner_sub_right,inner_smul_right,shift,sub_self,norm_zero]
  have b := sub_eq_zero.mp (norm_le_zero_iff.mp a)
  rw [b,mul_comm]
  rfl

theorem chiral_factor (u : H) (w : J.resolution.smooth)
    (hu : ∀ i x, ⟪u,(Z.fields.susy.bar i x : H)⟫_ℂ = 0)
    (hw : ∀ i, Z.fields.susy.bar i w = 0) :
    ⟪u,(w:H)⟫_ℂ = ⟪u,(Z.fields.vacuum:H)⟫_ℂ * ⟪(Z.fields.vacuum:H),(w:H)⟫_ℂ :=
  orbit_factor Z u w (chiral_translation Z u w hu hw)

theorem fz_factor (A B : FZ Z.fields.susy) :
    ⟪Z.fields.vacuum,A.scalar (B.scalar Z.fields.vacuum)⟫_ℂ =
      ⟪Z.fields.vacuum,A.scalar Z.fields.vacuum⟫_ℂ *
      ⟪Z.fields.vacuum,B.scalar Z.fields.vacuum⟫_ℂ := by
  have h (F : FZ Z.fields.susy) (i : Fin 2) (x : J.resolution.smooth) :
      Z.fields.susy.bar i (F.scalar x) = F.scalar (Z.fields.susy.bar i x) :=
    DFunLike.congr_fun (sub_eq_zero.mp (show
      Z.fields.susy.bar i * F.scalar - F.scalar * Z.fields.susy.bar i = 0 from F.chiral i)) x
  have hu (i : Fin 2) (x : J.resolution.smooth) :
      ⟪A.scalarStar Z.fields.vacuum,Z.fields.susy.bar i x⟫_ℂ = 0 := by
    rw [← inner_conj_symm,← A.adjoint,← h,Z.fields.susy.adj_bar,(Z.vacuum_susy i).1,
      inner_zero_right,map_zero]
  have hw (i : Fin 2) : Z.fields.susy.bar i (B.scalar Z.fields.vacuum) = 0 := by
    rw [h,(Z.vacuum_susy i).2,map_zero]
  have adj (x : J.resolution.smooth) :
      ⟪Z.fields.vacuum,A.scalar x⟫_ℂ = ⟪A.scalarStar Z.fields.vacuum,x⟫_ℂ := by
    rw [← inner_conj_symm,A.adjoint,inner_conj_symm]
  rw [adj,adj]
  exact chiral_factor Z (A.scalarStar Z.fields.vacuum) _ hu hw

#print axioms XuGap.EnergyUnits.orbit_factor
#print axioms XuGap.EnergyUnits.chiral_factor
#print axioms XuGap.EnergyUnits.fz_factor
end EnergyUnits
end XuGap
