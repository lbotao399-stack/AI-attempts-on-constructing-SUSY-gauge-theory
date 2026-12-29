import PhysicalSelection.FluxGraph

/-! Take the common positive heat sequence to zero on the full smooth
graph. No a priori choice of a point Ward identity is used. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 2600000
variable {H U : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup U] [Module ℂ U] {J : JointSpectrum H}
    (K : OriginalU11RawFlux851 (V := U) J) (M N : OriginalU06HeatFamily851 J)
local notation "D" => J.resolution.smooth

theorem flux_heat {r : ℝ} (hr : 0 < r) :
    M.matrix r = heatInsert (originalU06PointForm851 M) hr := by
  have e (v : H) : originalWordHeatMap851 J hr v = smoothed J hr v := by
    apply Subtype.ext
    change J.read (originalWordHeatSymbol851 r) v = J.read (heat r) v
    rw [show originalWordHeatSymbol851 r = heat r from funext fun p => by
      rw [originalWordHeatSymbol851,heat,neg_mul]]
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [heat_entry,← e,← e]
  simpa only [neg_zero,J.move_zero,ContinuousLinearMap.one_apply] using
    (originalU11PointRead_heat851 J M 0 hr u v).symm

omit [CompleteSpace H] in
theorem flux_limit (u v : D) :
    Tendsto (fun n => ⟪(u:H),M.matrix (originalWordHeatTime851 n) v⟫_ℂ)
      atTop (𝓝 (originalU06Read851 M 0 u v)) := by
  apply (originalU11PointRead_heatLimit851 J M 0 u v).congr'
  exact Eventually.of_forall fun n => by
    simpa only [neg_zero,J.move_zero,ContinuousLinearMap.one_apply] using
      originalU11PointRead_heat851 J M 0 (originalWordHeatTime_pos851 n) u v

theorem flux_point (i : Fin 2) (p : Bool)
    (h : originalU11PointHeatMatrix851 K M N p (K.q i) (K.bar i)) (x y : D) :
    (if p then originalU06Read851 M 0 (originalRawBar851 J K i x) y +
      originalU06Read851 M 0 x (originalRawQ851 J K i y)
    else originalU06Read851 M 0 (originalRawBar851 J K i x) y -
      originalU06Read851 M 0 x (originalRawQ851 J K i y)) = originalU06Read851 N 0 x y := by
  have l := flux_limit M (originalRawBar851 J K i x) y
  have r := flux_limit M x (originalRawQ851 J K i y)
  have s := flux_limit N x y
  have e (n : ℕ) := flux_matrix K (M.matrix (originalWordHeatTime851 n))
    (N.matrix (originalWordHeatTime851 n)) i p (fun u v => by
      simpa only [neg_zero,J.move_zero,ContinuousLinearMap.one_apply] using h n 0 v u) x y
  cases p
  · exact tendsto_nhds_unique_of_eventuallyEq (l.sub r) s (Eventually.of_forall e)
  · exact tendsto_nhds_unique_of_eventuallyEq (l.add r) s (Eventually.of_forall e)

#print axioms XuGap.NativeSchwartz.flux_heat
#print axioms XuGap.NativeSchwartz.flux_limit
#print axioms XuGap.NativeSchwartz.flux_point
end XuGap.NativeSchwartz
