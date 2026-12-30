import SelectedSector.FaceIntegral

/-! The bounded-field pairing is a real continuous linear map
in the full ordered matrix element. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} {w : Y → ℂ}

theorem face_weight_int (hw : Integrable w μ) (f : C(Y, ℂ)) :
    Integrable (fun y => f y * w y) μ :=
  hw.bdd_mul f.continuous.aestronglyMeasurable ⟨‖f‖,f.norm_coe_le_norm⟩

def faceFunctional (hw : Integrable w μ) : C(Y, ℂ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun f => ∫ y, f y * w y ∂μ
       map_add' := by
         intro f g
         simp only [ContinuousMap.add_apply,add_mul]
         exact integral_add (face_weight_int hw f) (face_weight_int hw g)
       map_smul' := by
         intro r f
         simp only [ContinuousMap.smul_apply,smul_mul_assoc,RingHom.id_apply,integral_smul]
    } : C(Y, ℂ) →ₗ[ℝ] ℂ) (∫ y, ‖w y‖ ∂μ) (by
      intro f
      change ‖∫ y, f y * w y ∂μ‖ ≤ _
      rw [mul_comm,← integral_const_mul]
      exact norm_integral_le_of_norm_le (hw.norm.const_mul ‖f‖)
        (Eventually.of_forall fun y => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)))

theorem face_functional_apply (hw : Integrable w μ) (f : C(Y, ℂ)) :
    faceFunctional hw f = ∫ y, f y * w y ∂μ := rfl

#print axioms XuGap.SelectedSector.face_weight_int
#print axioms XuGap.SelectedSector.faceFunctional
#print axioms XuGap.SelectedSector.face_functional_apply
end XuGap.SelectedSector
