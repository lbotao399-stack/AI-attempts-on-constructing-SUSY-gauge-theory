import GoldColumn
import YM.CF.Vale.Spur

/-! # The actual Month threshold and the coupling at the last retained step -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.CF.Vale YM.Lattice YM.Wilson YM.Tree MeasureTheory Filter ConnectedCutoff
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye YM.CF.Scree
open YM.Push.SectorMeasure (Chi)
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace ComplexOrder
noncomputable section

variable {K : Pressure.Teller SU.group} {R : RG.Patch}
    {L : Precision.ChartRatio SU.group}
    (V : Grace K R L) {δ : ℝ} {B : Side} {P : Grasp V.U B δ} (W : Grace.GivenX V P)
    {n : ℕ}

theorem month_chiral_entry :
    ∀ᶠ k : ℕ in atTop, ∀ (x : ℝ), 1 ≤ x → ∀ (H : Month x 1 6 2 n V W)
      (m : Side) (b : ℝ), ChiralEntry (cell m B R.L k) 0
        (actionCutoff (H.a k).threshold b (flowAction K.top.clip)) := by
  obtain ⟨_,_,he⟩ := mesh_entries R.L (lt_of_lt_of_le (by decide : 1 < 4) V.tallX)
  filter_upwards [he] with k hk x hx H m b
  rw [(H.boot k).1]
  exact (hk m B).1 x b (zero_le_one.trans hx) K.top.clip

theorem retained_penalty_bound {β X Y : ℝ} (hl : X / 8 ≤ Y)
    (hu : Y ≤ X / 2) (hb : β = 4*Y) (c : ℝ) :
    |β*c| ≤ (2*X) * |c| := by
  have hn : 0 ≤ β := by linarith
  rw [abs_mul,abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

end
end Paper.Occupied
