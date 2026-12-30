import SelectedSector.SlabSmear

/-! Identify the integrand on its support with the original point
form between the two exact positive heat buffers, in the physical
time coordinate. Off the support only continuity is needed. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H}
variable {ι : Type} (M : ι → OriginalU06HeatFamily851 S)
variable (h : ℕ) (a : Node ι)

theorem delay.join {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 < a+b) (u : H) :
    (originalWordHeatMap851 S hs u:H) = delay S a (delay S b u) := by
  change originalU06HeatOp851 S (a+b) u = _
  rw [originalU06HeatOp_add851 S ha hb,delay,delay,max_eq_left ha,max_eq_left hb]
  rfl

theorem heat_point {t : ℝ} (ht : 0 < t) (s r : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (X : OriginalU06HeatFamily851 S) (y : Momentum) (u v : H) :
    ⟪u,delay S s (S.transport y (X.matrix t) (delay S r v))⟫_ℂ =
      originalU06Read851 X y
        (originalWordHeatMap851 S (add_pos_of_pos_of_nonneg ht hs) u)
        (originalWordHeatMap851 S (add_pos_of_pos_of_nonneg ht hr) v) := by
  have e (b : ℝ) (hb : 0 ≤ b) (w : H) :
      originalWordHeatMap851 S (add_pos_of_pos_of_nonneg ht hb) w =
        originalWordHeatMap851 S ht (delay S b w) := by
    apply Subtype.ext
    rw [delay.join ht.le hb]
    unfold delay
    rw [max_eq_left ht.le]
    rfl
  rw [e _ hs,e _ hr,originalU11PointRead_heat851,JointSpectrum.transport_apply]
  change _ = ⟪S.move (-y) (delay S s u),X.matrix t (S.move (-y) (delay S r v))⟫_ℂ
  rw [S.move_inner,neg_neg]
  exact (originalU06Heat_self851 (le_max_right s 0) u _).symm

theorem Node.read_at (x : Momentum) (hx : ‖x‖ ≤ originalWordHeatTime851 h / 8)
    (u v : H) :
    let ht := half_pos (originalWordHeatTime_pos851 h)
    ⟪u,a.shifted M h x v⟫_ℂ = originalU06Read851 (M a.i) (spaceVector (a.y+(splitPosition x).2))
      (originalWordHeatMap851 S (add_pos ht (Node.noClip h hx).1) (euclideanStep S a.before u))
      (originalWordHeatMap851 S (add_pos ht (Node.noClip h hx).2) (euclideanStep S a.after v)) := by
  simp only [shifted,ContinuousLinearMap.mul_apply]
  rw [euclideanStep,← originalU06Heat_self851 (Nat.cast_nonneg _)]
  exact heat_point (half_pos (originalWordHeatTime_pos851 h)) _ _ (Node.noClip h hx).1.le
    (Node.noClip h hx).2.le _ _ _ _

#print axioms XuGap.SelectedSector.delay.join
#print axioms XuGap.SelectedSector.heat_point
#print axioms XuGap.SelectedSector.Node.read_at
end XuGap.SelectedSector
