import XuGap.ColumnRotate

/-!
# Localization radius of a translated compact polynomial after the time smear
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
  (X : ContinuumSector S L ι)


variable {O W : Set Momentum} {p : Bool}

theorem LocalPolynomial.enlarge {a : Module.End ℂ S.resolution.smooth}
    {F : ContinuumFields S.resolution ι} (h : LocalPolynomial F O p a) (k : O ⊆ W) :
    LocalPolynomial F W p a := by
  induction h with
  | zero b => exact .zero b
  | unit => exact .unit
  | basic i f hf hs => exact .basic _ _ hf (hs.trans k)
  | add _ _ a b => exact .add a b
  | scale z _ a => exact .scale z a
  | product _ _ a b => exact .product a b

theorem columnBall_shift (e : GapScale) {r R : ℝ} (b : ContDiffBump (0:ℝ))
    (h : r+b.rOut ≤ R) (y : Spatial) {t : ℝ} (ht : b.normed volume t ≠ 0) :
    translated (scaledPosition e t y) (columnBall e r 0) ⊆ columnBall e R y := by
  have ha : t ∈ Function.support (b.normed volume) := ht
  rw [b.support_normed_eq,Metric.mem_ball,dist_zero_right] at ha
  intro z hz
  change z-scaledPosition e t y ∈ columnBall e r 0 at hz
  simp only [columnBall,map_zero,smul_zero,Metric.mem_closedBall,dist_zero_right] at hz
  rw [columnBall,Metric.mem_closedBall,dist_eq_norm]
  refine (norm_sub_le_norm_sub_add_norm_sub z (scaledPosition e t y) _).trans ?_
  have hv : ‖jointVector (t,y) - spaceVector y‖ = ‖t‖ := by
    have he : jointVector (t,y)-spaceVector y = jointVector (t,0) := by
      change jointVector (t,y)-jointVector (0,y) = _
      rw [← map_sub]
      simp
    rw [he]
    have a := split_square (jointVector (t,0))
    rw [split_joint] at a
    change ‖jointVector (t,0)‖^2 = t^2 + ‖(0:Spatial)‖^2 at a
    rw [Real.norm_eq_abs]
    nlinarith [norm_zero (E := Spatial),norm_nonneg (jointVector (t,0)),abs_nonneg t,sq_abs t]
  have he := inv_pos.mpr e.property.1
  rw [scaledPosition,← smul_sub,norm_smul,Real.norm_of_nonneg he.le,hv]
  exact (add_le_add hz (mul_le_mul_of_nonneg_left ha.le he.le)).trans
    (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left h he.le)

theorem ContinuumSector.column_reading {A : CoreField S.resolution.smooth} {r R : ℝ}
    (e : GapScale) (b : ContDiffBump (0:ℝ)) (hr : r+b.rOut ≤ R)
    (ha : LocalCorePair X.fields (columnBall e r 0) p A) (y : Spatial) (v : H) (t : ℝ) :
    LocalVector X.fields (columnBall e R y) p ((S.input e).includeBand v)
      (b.normed volume t • A.movingColumn e y v t)
      (b.normed volume t • A.reverse.movingColumn e y v t) := by
  let P := localReadings X.fields (columnBall e R y) p ((S.input e).includeBand v)
  by_cases ht : b.normed volume t = 0
  · rw [ht,zero_smul,zero_smul]
    exact subset_closure P.zero_mem
  let T := S.shiftSymmetry (scaledPosition e t y)
  have h := X.carries_shift (scaledPosition e t y) (columnBall e r 0)
  have hi := columnBall_shift e b hr y ht
  have k : LocalCorePair X.fields (columnBall e R y) p (T.map A) :=
    ⟨(h.polynomial ha.1).enlarge hi,(h.polynomial ha.2).enlarge hi⟩
  rw [A.moving_value,A.reverse.moving_value]
  exact subset_closure (P.smul_mem (b.normed volume t) (show
    (((T.map A).act ((S.input e).includeBand v) : H),
      ((T.map A).back ((S.input e).includeBand v) : H)) ∈ P from ⟨T.map A,k,rfl⟩))

#print axioms XuGap.LocalPolynomial.enlarge
#print axioms XuGap.columnBall_shift
#print axioms XuGap.ContinuumSector.column_reading

end XuGap
