import XuGap.PointApprox

/-!
# Placing a polynomial at one site and enlarging by a short time
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


variable (e : GapScale) (A : CoreField S.resolution.smooth)
    {r R : ℝ} {p : Bool} (y : Spatial)

def CoreField.placed :=
  (S.shiftSymmetry ((e:ℝ)⁻¹ • spaceVector y)).map A

def JointSpectrum.atSite (S : JointSpectrum H) (e : GapScale) (y : Spatial)
    (D : ℝ → H →L[ℂ] H) (d : ℝ) :=
  S.transport ((e:ℝ)⁻¹ • spaceVector y) (D d)

theorem CoreField.placed_corner :
    (A.placed e y).corner e = S.atSite e y (A.corner e) := by
  let z := (e:ℝ)⁻¹ • spaceVector y
  funext d
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [JointSpectrum.atSite,S.transport_inner,CoreField.corner_value,CoreField.corner_value]
  have he (x : H) : (S.input (d*e)).includeBand (S.move (-z) x) =
      S.translate (-z) ((S.input (d*e)).includeBand x) :=
    Subtype.ext (DFunLike.congr_fun (S.U_cut _ _).symm.eq x)
  rw [he,he]
  change ⟪_,S.move z _⟫_ℂ = ⟪S.move (-z) _,_⟫_ℂ
  rw [S.move_inner,neg_neg]
  rfl

omit [CompleteSpace H] in
theorem SliceGrowth.place {D : ℝ → H →L[ℂ] H} {m : ℕ} {C : ℝ}
    (h : SliceGrowth D m C) : SliceGrowth (S.atSite e y D) m C :=
  ⟨h.nonneg,fun j => (S.transport_bound _ _).trans (h.poly j)⟩

theorem ContinuumSector.placed_local
    (h : LocalCorePair X.fields (columnBall e r 0) p A) :
    LocalCorePair X.fields (columnBall e r y) p (A.placed e y) := by
  let z := (e:ℝ)⁻¹ • spaceVector y
  have hz : translated z (columnBall e r 0) = columnBall e r y := by
    ext x
    simp [translated,columnBall,Metric.mem_closedBall,dist_eq_norm,z]
  have hc := X.carries_shift z (columnBall e r 0)
  rw [hz] at hc
  exact ⟨hc.polynomial h.1,hc.polynomial h.2⟩

theorem columnBall_enlarge (h : r + ‖y‖ ≤ R) :
    columnBall e r y ⊆ columnBall e R 0 := by
  intro z hz
  have he := (inv_pos.mpr e.property.1).le
  rw [columnBall,Metric.mem_closedBall,dist_eq_norm] at hz
  rw [columnBall,map_zero,smul_zero,Metric.mem_closedBall,dist_zero_right]
  have hu := norm_sub_le_norm_sub_add_norm_sub z ((e:ℝ)⁻¹ • spaceVector y) 0
  simp only [sub_zero] at hu
  refine hu.trans ?_
  rw [norm_smul,Real.norm_of_nonneg he,spaceVector_norm]
  exact (add_le_add hz le_rfl).trans (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left h he)

#print axioms XuGap.CoreField.placed_corner
#print axioms XuGap.SliceGrowth.place
#print axioms XuGap.ContinuumSector.placed_local
#print axioms XuGap.columnBall_enlarge

end XuGap
