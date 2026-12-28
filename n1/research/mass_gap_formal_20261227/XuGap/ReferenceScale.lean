import XuGap.ChartMotion
import XuGap.PairUnit

/-!
# Reuse of one polynomial sequence after changing physical units

We keep the actual core polynomial fixed and compress to a smaller
energy band. Its original localization ball still suffices.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)

variable {X} (e : GapScale) {D F : ℝ → H →L[ℂ] H} {r : ℝ} {p q : Bool}
  {x y : Spatial} {b : ContDiffBump (0:ℝ)}
  (d : FieldApprox X physicalUnit r p D) (f : FieldApprox X physicalUnit r q F)

theorem CoreField.reference_corner (A : CoreField S.resolution.smooth) (c : ℝ) :
    A.corner e c = A.corner physicalUnit (c*e) := by
  simp only [CoreField.corner,physicalUnit,mul_one]

omit [CompleteSpace H] in
theorem CoreField.reference_place (A : CoreField S.resolution.smooth) (x : Spatial) :
    A.placed e x = A.placed physicalUnit ((e:ℝ)⁻¹ • x) := by
  simp only [CoreField.placed,physicalUnit,inv_one,one_smul,map_smul]

theorem GapScale.enlarges {r : ℝ} (hr : 0 ≤ r) : r ≤ (e:ℝ)⁻¹*r :=
  le_mul_of_one_le_left hr ((one_le_inv₀ e.property.1).mpr e.property.2)

def FieldApprox.toScale (hr : 0 ≤ r) (h : CoherentSlice S physicalUnit D) :
    FieldApprox X e r p (fun c => D (c*e)) where
  A := d.A
  k := d.k
  K := d.K
  radius n := by
    have hs : columnBall physicalUnit r 0 ⊆ columnBall e r 0 := by
      simp only [columnBall,physicalUnit,map_zero,smul_zero,inv_one,one_mul]
      exact Metric.closedBall_subset_closedBall (GapScale.enlarges e hr)
    exact ⟨(d.radius n).1.enlarge hs,(d.radius n).2.enlarge hs⟩
  growth n := by
    refine ⟨(d.growth n).nonneg,fun j => ?_⟩
    have ht : (1+(j:ℝ)) * e ≤ 1+j :=
      mul_le_of_le_one_right (by positivity) e.property.2
    rw [CoreField.reference_corner,← (d.A n).corner_nested physicalUnit ht]
    exact (block_norm _ _ _ (S.cut_band _).contraction (S.cut_band _).contraction).trans
      ((d.growth n).poly j)
  limit j := by
    exact (d.real_limit h (mul_pos (by positivity : 0 < 1+(j:ℝ)) e.property.1)).congr'
      (Eventually.of_forall fun n => ((d.A n).reference_corner e _).symm)

#print axioms XuGap.CoreField.reference_corner
#print axioms XuGap.CoreField.reference_place
#print axioms XuGap.GapScale.enlarges

end XuGap
