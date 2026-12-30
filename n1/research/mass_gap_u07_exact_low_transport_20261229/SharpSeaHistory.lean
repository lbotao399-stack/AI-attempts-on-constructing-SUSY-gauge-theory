import XuGap.SeaSample

/-!
# Measured absolute differences at all original heights

The two rows in each line and their replacements use the same
projection. This includes the marked unit, with no extra rank factor.
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.Measured.Sea
namespace XuGap.SharpLow

variable {n : ℕ} [NeZero n] {I Ω : Type} [MeasurableSpace Ω]

def piece (U : Config n) (m : ℝ) (u v : Slot n → ℂ) (fine : Bool) (P : Op n) :=
  (1-(m:ℂ)) * ((u ᵥ* P) ⬝ᵥ green U m *ᵥ dualRow v) +
    if fine then (u ᵥ* P) ⬝ᵥ (1:Op n) *ᵥ dualRow v else 0

theorem piece_meas (D : History n Ω) (β : ℝ) {m : ℝ} (hm : 0 < m)
    {u v : Ω → Slot n → ℂ} (hu : Measurable u) (hv : Measurable v) (fine : Bool)
    {P : D.live β → Op n} (hp : Measurable P) :
    Measurable (fun z => piece (D.link z.val) m (u z.val) (v z.val) fine (P z)) := by
  have r := row_meas (hu.comp measurable_subtype_coe) hp
  have d := dual_meas (hv.comp (measurable_subtype_coe (p := fun z => z ∈ D.live β)))
  apply (measurable_const.mul (dot_meas r (column_meas (D.green_meas β hm) d))).add
  cases fine
  · exact measurable_const
  · exact dot_meas r (column_meas measurable_const d)

variable (S : Experiment n I Ω) (i j : I)

def totalChange (ω : Ω) :=
  ∑ x ∈ (S.showAt ω).grid, ‖(S.showAt ω).actual i j x - (S.showAt ω).refLine i j x‖

theorem change_nonneg (ω : Ω) : 0 ≤ totalChange S i j ω :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem change_meas (h : S.Regular) : AEMeasurable (totalChange S i j) S.μ := by
  apply S.D.extend S.β S.even S.m
  simp only [totalChange,Experiment.show_live]
  apply spectral_sum (S.D.grid S.β) (S.D.project_meas S.β)
    (fun z _ P => ‖piece (S.D.link z.val) S.m (S.r i z.val) (S.r j z.val) (S.fine i j) P -
                   piece (S.D.link z.val) S.m (S.t i z.val) (S.t j z.val) (S.fine i j) P‖)
  · intro x P _ hp
    exact ((piece_meas S.D S.β S.pos (h.shifted i) (h.shifted j) _ hp).sub
      (piece_meas S.D S.β S.pos (h.comparison i) (h.comparison j) _ hp)).norm
  · intro z x
    simp [piece,Matrix.vecMul_zero]

#print axioms XuGap.SharpLow.piece
#print axioms XuGap.SharpLow.piece_meas
#print axioms XuGap.SharpLow.totalChange
#print axioms XuGap.SharpLow.change_nonneg
#print axioms XuGap.SharpLow.change_meas

end XuGap.SharpLow
