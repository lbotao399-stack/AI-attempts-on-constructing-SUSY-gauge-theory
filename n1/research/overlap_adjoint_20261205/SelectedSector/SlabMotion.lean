import SelectedSector.PositiveDelay

/-! Move a single insertion inside its prescribed slab. Moving
it forward adds time on the left and subtracts it on the right.
A half-width of heat remains on both sides of the point form. -/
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

def Node.shifted (x : Momentum) :=
  euclideanStep S a.before *
  (delay S (originalWordHeatTime851 h / 2 + x 0) *
    S.transport (spaceVector (a.y + (splitPosition x).2))
      ((M a.i).matrix (originalWordHeatTime851 h / 2)) *
    delay S (originalWordHeatTime851 h / 2 - x 0)) *
  euclideanStep S a.after

theorem Node.noClip {x : Momentum} (hx : ‖x‖ ≤ originalWordHeatTime851 h / 8) :
    0 < originalWordHeatTime851 h / 2 + x 0 ∧ 0 < originalWordHeatTime851 h / 2 - x 0 := by
  have e : |x 0| ≤ originalWordHeatTime851 h / 8 := (PiLp.norm_apply_le x 0).trans hx
  rw [abs_le] at e
  constructor <;> linarith [originalWordHeatTime_pos851 h]

theorem Node.shifted_zero : a.shifted M h 0 = a.op M h := by
  simp only [shifted,PiLp.zero_apply,add_zero,sub_zero,
    show splitPosition 0 = 0 from rfl,Prod.snd_zero,delay,
    max_eq_left (half_pos (originalWordHeatTime_pos851 h)).le,
    heat_transport _ _ _ (originalWordHeatTime_pos851 h)]
  rfl

theorem Node.shifted_bound (x : Momentum) :
    ‖a.shifted M h x‖ ≤ ‖(M a.i).matrix (originalWordHeatTime851 h / 2)‖ := by
  have he (k) : ‖euclideanStep S k‖ ≤ 1 := originalU06HeatOp_norm851 S (Nat.cast_nonneg _)
  have hl (A B : H →L[ℂ] H) (hA : ‖A‖ ≤ 1) : ‖A*B‖ ≤ ‖B‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hA)
  have hr (A B : H →L[ℂ] H) (hB : ‖B‖ ≤ 1) : ‖A*B‖ ≤ ‖A‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hB)
  exact (hr _ _ (he _)).trans ((hl _ _ (he _)).trans ((hr _ _ (delay.norm _ _)).trans
    ((hl _ _ (delay.norm _ _)).trans (S.transport_bound _ _))))

theorem Node.shifted_cont (v : H) : Continuous (fun x => a.shifted M h x v) := by
  let y (x : Momentum) := spaceVector (a.y + (splitPosition x).2)
  have hy : Continuous y :=
    spaceVector.continuous.comp (continuous_const.add splitPosition_continuous.snd)
  apply (euclideanStep S a.before).continuous.comp
  apply delay.cont S (continuous_const.add (by fun_prop))
  apply S.move_cont hy
  apply ((M a.i).matrix (originalWordHeatTime851 h / 2)).continuous.comp
  apply S.move_cont hy.neg
  exact delay.cont S (continuous_const.sub (by fun_prop)) continuous_const

#print axioms XuGap.SelectedSector.Node.shifted
#print axioms XuGap.SelectedSector.Node.noClip
#print axioms XuGap.SelectedSector.Node.shifted_zero
#print axioms XuGap.SelectedSector.Node.shifted_bound
#print axioms XuGap.SelectedSector.Node.shifted_cont
end XuGap.SelectedSector
