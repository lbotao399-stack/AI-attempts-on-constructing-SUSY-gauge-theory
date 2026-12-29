import PhysicalSelection.FluxSquare

/-! In a selected rank-one ground space the actual product has value
the square of the original point insertion at the origin. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 1800000
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : JointSpectrum H} (M : OriginalU06HeatFamily851 J)
    (v : H) (unit : ⟪v,v⟫_ℂ = 1) (rank : ∀ z, J.cut 0 z = ⟪v,z⟫_ℂ • v)

include unit rank in
omit [CompleteSpace H] in
theorem scalar_heat_origin (Ω : J.resolution.smooth) (hv : (Ω:H) = v)
    {t : ℝ} (ht : 0 < t) :
    ⟪v,M.matrix t v⟫_ℂ = originalU06Read851 M 0 Ω Ω := by
  have hg : J.cut 0 v = v := by rw [rank,unit,one_smul]
  have hh : originalWordHeatMap851 J ht v = Ω := by
    apply Subtype.ext
    change J.read (originalWordHeatSymbol851 t) v = (Ω:H)
    rw [ground_symbol hg (originalWordHeatBounded851 ht.le),hv]
    simp [originalWordHeatSymbol851]
  have h := originalU11PointRead_heat851 J M 0 ht v v
  rwa [hh,neg_zero,J.move_zero,ContinuousLinearMap.one_apply,eq_comm] at h

include unit rank in
omit [CompleteSpace H] in
theorem scalar_heat_square (Ω : J.resolution.smooth) (hv : (Ω:H) = v) :
    ⟪v,((J.cut 0 * M.matrix 1) * (J.cut 0 * M.matrix 1)) v⟫_ℂ =
        originalU06Read851 M 0 Ω Ω ^ 2 := by
  rw [← scalar_heat_origin M v unit rank Ω hv zero_lt_one]
  simp only [ContinuousLinearMap.mul_apply,rank,map_smul,inner_smul_right,unit,mul_one,pow_two]

#print axioms XuGap.NativeSchwartz.scalar_heat_origin
#print axioms XuGap.NativeSchwartz.scalar_heat_square
end XuGap.NativeSchwartz
