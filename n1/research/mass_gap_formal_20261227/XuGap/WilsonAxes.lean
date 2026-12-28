import XuGap.RotatedKernel

/-!
# Transport of the inward Wilson expansion without a second set of data
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {G : LorentzAction J Λ} (B : AdaptedBoost G 1) {c : ℝ}
variable (M : WilsonWord (H →L[ℂ] H)) (m : ℕ)

def WilsonWord.rotate : WilsonWord (H →L[ℂ] H) where
  n := M.n
  c := M.c
  O i := B.axisKernel (M.O i)
  R t := B.axisKernel (M.R t)
  local_c := M.local_c
  local_R t ht :=
    ⟨B.axisKernel.integrable_comp (M.local_R t ht).1,
      B.axisKernel.integrable_comp (M.local_R t ht).2⟩
  measurable := B.axisKernel.continuous.comp_aestronglyMeasurable M.measurable
  decay := by
    simpa only [B.axis_isometric] using M.decay

omit [CompleteSpace H] in
theorem WilsonWord.rotate_field (t : ℝ) :
    (M.rotate B).field t = B.axisKernel (M.field t) := by
  simp only [field,rotate,map_add,map_sum,map_smul]

theorem WilsonWord.rotate_integrated (P : FinitePart) :
    (M.rotate B).integrated P = B.axisKernel (M.integrated P) := by
  simpa only [ContinuousLinearMap.id_apply] using
    (M.rotate B).two_maps M P (ContinuousLinearMap.id ℂ _) B.axisKernel
      (fun t _ => M.rotate_field B t)

theorem AdaptedBoost.axes_restore (D : H →L[ℂ] H) (hc : 0 < c) :
    B.axesAt c (J.restore m D c) = J.restore m (B.axisKernel D) c := by
  apply ContinuousLinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  have a := J.restore_coherent m (B.axisKernel D) hc le_rfl
  simp only [physicalUnit,mul_one,compressed] at a
  rw [B.axes_entry,← (G.motion B.g).W.inner_map_map,← B.axis_apply (J.restore m D c),
    B.axis_restore,B.axis_value,B.axis_value,(J.cut_band _).hermitian,
    ← ContinuousLinearMap.mul_apply,← ContinuousLinearMap.mul_apply,a]

#print axioms XuGap.WilsonWord.rotate_field
#print axioms XuGap.WilsonWord.rotate_integrated
#print axioms XuGap.AdaptedBoost.axes_restore

end XuGap
