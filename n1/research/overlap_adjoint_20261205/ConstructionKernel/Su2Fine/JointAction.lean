import Su2Fine.Congruence
import Su2Block.Translation

/-! The full fine coefficient at fixed coarse field, and the triangular change to the centered Gaussian. Both use the same physical mean as the conditional image. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open CliffordAlgebra

def translate (T : Test (Slot n) →ₗ[ℂ] Test (Slot l)) : Mixed n l →ₗ[ℂ] Mixed n l :=
  (LinearMap.fst ℂ _ _).prod ((T.comp (LinearMap.fst ℂ _ _)) + LinearMap.snd ℂ _ _)

theorem undo (T : Test (Slot n) →ₗ[ℂ] Test (Slot l)) (p : Combined n l) :
    ExteriorAlgebra.map (translate (-T)) (ExteriorAlgebra.map (translate T) p) = p := by
  have he : (translate (-T)).comp (translate T) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · rfl
    change -(T x.1) + (T x.1 + x.2) = x.2
    abel
  rw [← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map,he,ExteriorAlgebra.map_id]
  rfl

theorem change_tests (T : Test (Slot n) →ₗ[ℂ] Test (Slot l))
    (p : Bra (Slot n)) (q : Bra (Slot l)) :
    ExteriorAlgebra.map (translate T)
      (ExteriorAlgebra.map (jointRow (0 : Test (Slot n) →ₗ[ℂ] Test (Slot l))) p *
       ExteriorAlgebra.map (includeFine n l) q) =
    ExteriorAlgebra.map (jointRow T) p * ExteriorAlgebra.map (includeFine n l) q := by
  have he : (translate T).comp (jointRow 0) = jointRow T := by
    apply LinearMap.ext
    intro x
    exact Prod.ext rfl (add_zero (T x))
  have hf : (translate T).comp (includeFine n l) = includeFine n l := by
    apply LinearMap.ext
    intro x
    exact Prod.ext rfl (by change T 0 + x = x; rw [map_zero,zero_add])
  simp only [map_mul,← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map,he,hf]

variable [NeZero n] (U : Config (n*3)) (m : ℝ)

def action : Combined n (n*3) :=
  (1/2:ℂ) • (ExteriorAlgebra.map (includeFine n (n*3)) (quadratic (majoranaMatrix U m)) +
    (3:ℂ) • ExteriorAlgebra.map (jointRow (-(mean U).vecMulLinear)) (quadratic charge))

omit [NeZero n] in
theorem scalar_image {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (T : X →ₗ[ℂ] Y) (z : ℂ) (p : ExteriorAlgebra ℂ X) :
    ExteriorAlgebra.map T (z • p) = z • ExteriorAlgebra.map T p :=
  (ExteriorAlgebra.map T).toLinearMap.map_smul z p

theorem fine_part :
    ExteriorAlgebra.map (LinearMap.snd ℂ _ _) (action U m) =
      (1/2:ℂ) • quadratic (charge * lifted U m) := by
  have he : (LinearMap.snd ℂ _ _).comp (includeFine n (n*3)) = LinearMap.id := rfl
  have hf : (LinearMap.snd ℂ _ _).comp (jointRow (-(mean U).vecMulLinear)) =
      -(mean U).vecMulLinear := rfl
  simp only [action,scalar_image,map_add,← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map,he,
    ExteriorAlgebra.map_id,AlgHom.id_apply,hf,
    minus_pull,lifted_precision,quadratic_add,quadratic_smul]

theorem centered_action :
    ExteriorAlgebra.map (translate (mean U).vecMulLinear) (action U m) =
      (1/2:ℂ) • (ExteriorAlgebra.map (includeFine n (n*3)) (quadratic (majoranaMatrix U m)) +
        (3:ℂ) • ExteriorAlgebra.map (jointRow 0) (quadratic charge)) := by
  let T := (mean U).vecMulLinear
  have he : (translate T).comp (jointRow (-T)) = jointRow 0 := by
    apply LinearMap.ext
    intro x
    exact Prod.ext rfl (add_neg_cancel (T x))
  have hf : (translate T).comp (includeFine n (n*3)) = includeFine n (n*3) := by
    apply LinearMap.ext
    intro x
    exact Prod.ext rfl (by change T 0 + x = x; rw [map_zero,zero_add])
  dsimp only [T] at he hf
  simp only [action,map_smul,map_add,← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map,hf,he]

omit [NeZero n] in
theorem actual_integral (p : Bra (Slot n)) (q : Bra (Slot (n*3))) :
    integrateNoise n (n*3) (1/3) (ExteriorAlgebra.map (translate (mean U).vecMulLinear)
      (ExteriorAlgebra.map (jointRow (0 : Test (Slot n) →ₗ[ℂ] Test (Slot (n*3)))) p *
        ExteriorAlgebra.map (includeFine n (n*3)) q)) = pull (mean U) (1/3) p * q := by
  rw [change_tests,translation]

end XuGap.Su2Construction.Fine
end
