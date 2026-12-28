import XuGap.ActualSpatialQuadratic
import XuGap.ActualFieldGraphEffect
import XuGap.TranslationWaves
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : JointSpectrum H)
def actualUCore (z : FourMomentum) (x : S.resolution.smooth) : S.resolution.smooth :=
  ⟨S.U z x,S.U_smooth z x.property⟩

theorem actualEffect_spatial_domination (F G : Module.End ℂ S.resolution.smooth)
    (h : ∀ u v : S.resolution.smooth, ⟪(F u:H),(v:H)⟫_ℂ=⟪(u:H),(G v:H)⟫_ℂ)
    (t : ℝ) (ht : 0 < t) (μ : Measure FourMomentum) [IsProbabilityMeasure μ]
    (x : S.resolution.smooth)
    (hi : Integrable (fun z => ‖G (actualUCore S (-z) x)‖^2) μ)
    (C : ℝ)
    (hSquare : (∫ z, ‖G (actualUCore S (-z) x)‖^2 ∂μ) ≤ C*‖x‖^2) :
    let A := (actualFieldGraph S.resolution.smooth F G S.resolution.dense h).effect t
    0 ≤ (actualSpatialQuadratic S A μ x).re ∧
      (actualSpatialQuadratic S A μ x).re ≤ (C/t^2)*‖x‖^2 := by
  let Q := actualFieldGraph S.resolution.smooth F G S.resolution.dense h
  let A := Q.effect t
  change 0 ≤ (actualSpatialQuadratic S A μ x).re ∧
    (actualSpatialQuadratic S A μ x).re ≤ (C/t^2)*‖x‖^2
  have hiA := actualSpatialMatrix_integrable S A μ x
  have eq : (actualSpatialQuadratic S A μ x).re =
      ∫ z,(actualSpatialMatrix S A x z).re ∂μ := by
    exact (Complex.reCLM.integral_comp_comm hiA).symm
  rw [eq]
  constructor
  · apply integral_nonneg
    intro z
    change 0 ≤ (⟪S.U (-z) x,A (S.U (-z) x)⟫_ℂ).re
    unfold A
    rw [Q.effect_pair]
    positivity
  · have hd (z : FourMomentum) :
        (actualSpatialMatrix S A x z).re ≤ (t^2)⁻¹*‖G (actualUCore S (-z) x)‖^2 := by
      let v := actualUCore S (-z) x
      have h1 := Q.vacuum_cut ht (actualFieldGraph_dual S.resolution.smooth F G S.resolution.dense h v)
      change (⟪(v:H),A v⟫_ℂ).re ≤ _
      exact h1.trans_eq (by rw [div_pow,div_eq_mul_inv,mul_comm]; rfl)
    have hInt := integral_mono hiA.re (hi.const_mul _) hd
    rw [integral_const_mul] at hInt
    exact hInt.trans ((mul_le_mul_of_nonneg_left hSquare (by positivity)).trans_eq (by ring))

#print axioms XuGap.actualEffect_spatial_domination
end XuGap
