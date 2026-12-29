import CommonRing.OriginMatrix

/-! The unital entry is measured with the Hilbert inner product on the two projected external vectors. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 2000000

variable {H Λ ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (Z : ContinuumSector J Λ ι)
local notation "D" => J.resolution.smooth

theorem unit_of_matrix (i : ι)
    (h : ∀ j k u v, originMatrix Z i j k u v =
      ⟪J.resolution.band j u,J.resolution.band k v⟫_ℂ)
    (f : OriginalRealCompactTest) :
    (Z.fields.smear i f.val).act = (∫ x, f.val x) • 1 := by
  have e (u v : D) : (Z.fields.form i).read 0 u v = ⟪(u:H),(v:H)⟫_ℂ := by
    apply tendsto_nhds_unique (matrix_limit Z i u v)
    apply ((J.resolution.exhaustive u).inner (𝕜 := ℂ) (J.resolution.exhaustive v)).congr
    intro n
    simp only [h,sum_inner,inner_sum]
    exact Finset.sum_comm
  apply core_operator_ext
  intro u v
  rw [Z.fields.sample i f.val f.property.1,LinearMap.smul_apply,Module.End.one_apply,
    Submodule.coe_smul,inner_smul_right,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  rw [← Z.read_origin i x,e]
  change f.val x * ⟪J.move (-x) u,J.move (-x) v⟫_ℂ = _
  rw [J.move_inner,← ContinuousLinearMap.mul_apply,← J.move_add,neg_add_cancel,J.move_zero]
  rfl

#print axioms XuGap.NativeSchwartz.unit_of_matrix
end XuGap.NativeSchwartz
