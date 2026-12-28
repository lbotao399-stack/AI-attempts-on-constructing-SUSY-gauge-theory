import XuGap.ShortBump

/-!
# Every compact point label has local approximants

This uses the point growth of the sector alone. These bounds control
a single approximation process. A separate estimate on the limit
can have much better low energy behaviour.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


variable (i : ι) (e : GapScale) {r : ℝ}

def ContinuumSector.pointSlice (b : ℝ) := originOp (X.fields.form i) (b*e)

theorem ContinuumSector.bump_growth (b : ContDiffBump (0:Momentum)) :
    SliceGrowth ((X.fields.smear i (spacetimeBump b)).corner e)
      (fieldDegree (X.fields.form i))
      (fieldConstant (X.fields.form i) * 2^(fieldDegree (X.fields.form i))) := by
  have hc := fieldConstant_nonneg (X.fields.form i)
  refine ⟨by positivity,fun j => ?_⟩
  rw [X.bump_corner i e b (by positivity)]
  apply shortBump_bound
  intro z _
  have ht : 1+(1+(j:ℝ))*e ≤ 2*(1+(j:ℝ)) := by
    nlinarith [mul_le_of_le_one_right (by positivity : 0 ≤ 1+(j:ℝ)) e.property.2]
  rw [mul_assoc,← mul_pow]
  exact (physicalPoint_bound _ (mul_nonneg (by positivity) e.property.1.le) _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (add_nonneg zero_le_one (mul_nonneg (by positivity) e.property.1.le)) ht _) hc)

def ContinuumSector.pointApprox (hr : 0 < r) :
    FieldApprox X e r (X.fields.parity i) (X.pointSlice i e) :=
  let hr' := mul_pos (inv_pos.mpr e.property.1) hr
  let b := shortBump hr'
  {
    A := fun n => X.fields.smear i (spacetimeBump (b n))
    radius := fun n => by
      have h : tsupport (spacetimeBump (b n)) ⊆ columnBall e r 0 := by
        simpa only [columnBall,map_zero,smul_zero] using shortBump_local hr' n
      exact .basic i (spacetimeBump_compact _) h (spacetimeBump_compact _) h
        (fun z => Complex.conj_ofReal _)
    k := _
    K := _
    growth := fun n => X.bump_growth i e (b n)
    limit := fun j => by
      have hj : 0 ≤ 1+(j:ℝ) := by positivity
      simp_rw [X.bump_corner i e _ hj]
      exact shortBump_average hr' (X.point_continuous i (mul_nonneg hj e.property.1.le))
  }

#print axioms XuGap.ContinuumSector.bump_growth

end XuGap
