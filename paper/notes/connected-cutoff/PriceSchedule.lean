import PriceLoan
import PriceValid
import PriceOutside

/-! # The same two profiles and one fixed coupling shift at every late Month level -/
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.CF.Cube YM.CF.Vale YM.CF.Thera
open YM.CF.Paige YM.CF.Vale.Grace YM.CF.Skye YM.CF.Scree YM.CF.Spire YM.CF.Peaks
open Filter ConnectedCutoff YM.WilsonStartup YM.WilsonStartup.Start
open scoped ContDiff
noncomputable section

variable {K : Pressure.Teller SU.group} {R : RG.Patch} {L : Precision.ChartRatio SU.group}
    {V : Grace K R L} {δ : ℝ} {B : Side} {U : Grasp V.U B δ}

/-- Gauge-sector comparison with no exclusion on the smooth side.
All estimates are uniform in the lattice period and the Month witness. -/
theorem price_schedule (W : GivenX V U) {w : SU2 → ℝ} (hw : IsCutoff w)
    {x : ℝ} (hx : 0 < x) (hD : K.top.clip.direct ≤ 1) :
    ∃ (d : ℝ) (f r : ℝ → ℝ), matchedShift w d ∧ ContDiff ℝ ∞ f ∧ f 0 = 0 ∧
      _root_.deriv f 0 = 0 ∧ Continuous r ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop,
    ∀ (n : ℕ) (T : Month x 1 6 2 n V W) (b : ℝ), matchedX (hat R.L x (i+1)) b →
    ∀ N : ℕ+,
      let a := T.a (i+1)
      let D := K.top.clip
      let u := ε * meshSmallness R.L x i
      let A := pricePackets SU.group (N*2) f r D a b
      let E := priceSheet SU.group (N*2) f (b*(1-D.direct))
      let Z := priceSheet SU.group (N*2) 0 0
      let c := (Real.exp (b-d) * w 1) ^ Fintype.card (WilsonStartup.Cell (N*2))
      A.Valid a u u ∧ E.Valid a u 0 ∧ Z.Valid a 0 0 ∧
      ∀ Y : GaugeField (N*2),
        wilsonWeight (b-d) w Y = c * (priceRep D a b A).eval (portLinks Y) ∧
        (collar N a.threshold).indicator (wilsonWeight (b-d) w) Y =
          c * (priceRep D a b E).eval (portLinks Y) ∧
        wilsonWeight 0 (actionCutoff a.threshold b (flowAction D)) Y =
          (priceRep D a b Z).eval (portLinks Y) := by
  obtain ⟨d,f,hd,hf,hf0,hf1,h⟩ := price_month W hw hx hD
  obtain ⟨r,M,hr,hM,hv,hrw⟩ := price_profile hw d
  refine ⟨d,f,r,hd,hf,hf0,hf1,hr,fun ε he => ?_⟩
  let C := (Fintype.card PlaqAxes : ℝ) * Real.exp (1*5^4)
  have hC : 0 < C := by unfold C; positivity
  filter_upwards [h (ε/C) (div_pos he hC),price_loan_month W hx hD M he] with i hi hl
  intro n T b hb N
  obtain ⟨ha,σ,κ,γ,hloan,hpay,_,_,hk⟩ := hl n T
  obtain ⟨hg,hbounds⟩ := hi n T b hb
  have hu : 0 ≤ meshSmallness R.L x i := le_trans
    (one_div_nonneg.mpr (hx.le.trans (crown R.L x (i+1)))) (meshSmallness_lower R.L hx i)
  have hcost := mul_nonneg (div_pos he hC).le hu
  have hsum : Fintype.card PlaqAxes * (overhead (T.a (i+1)) * (ε/C * meshSmallness R.L x i)) =
      ε * meshSmallness R.L x i := by
    rw [overhead,(T.boot (i+1)).2.2.1,← mul_assoc]
    change C * (ε/C * _) = _
    rw [← mul_assoc,mul_div_cancel₀ _ hC.ne']
  refine ⟨?_,?_,price_hard_valid ..,fun Y =>
    ⟨price_eval Y hw ha b hrw hg,price_sheet_eval Y hw ha b hg,price_hard_eval Y ha b⟩⟩
  · exact price_valid_mono (pricePackets_valid (N*2) hf hf0 hf1 hcost hbounds hr ha hM hv
      hloan hpay hb.1) hsum.le hk
  exact price_valid_mono (priceSheet_valid (N*2) hf hf0 hf1 hcost hbounds) hsum.le le_rfl

end
end Paper.Occupied
