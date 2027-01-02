import PriceShift
import PriceMatched
import CoreMonth
import PriceDecay

/-! # Native smallness for each marked face at the top scale -/
set_option maxRecDepth 6000
set_option maxHeartbeats 900000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.CF.Cube YM.CF.Vale YM.CF.Thera
open YM.CF.Paige YM.CF.Vale.Grace YM.CF.Skye YM.CF.Scree YM.CF.Spire YM.CF.Peaks
open Filter ConnectedCutoff
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

theorem meshSmallness_lower (L : Side) {x : ℝ} (hx : 0 < x) (i : ℕ) :
    1 / hat L x (i+1) ≤ meshSmallness L x i := by
  have hi := hx.trans_le (crown L x i)
  have hj := hx.trans_le (crown L x (i+1))
  have hle : hat L x i ≤ hat L x (i+1) := by
    unfold hat
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_succ i) (pitch L))
  have h : (Real.sqrt (hat L x (i+1)))⁻¹ ≤ Pressure.temp (hat L x i) := by
    rw [Pressure.temp]
    have hs := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hi) (Real.sqrt_le_sqrt hle)
    simp only [one_div] at hs
    exact hs.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (sq_nonneg _)))
  change 1 / hat L x (i+1) ≤
    (Real.sqrt (Pressure.betaF SU.group (hat L x i) L))⁻¹ * Pressure.temp (hat L x i)
  rw [← hat_succ,one_div]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [← mul_inv,← sq,Real.sq_sqrt hj.le]

variable {K : Pressure.Teller SU.group} {R : RG.Patch} {L : Precision.ChartRatio SU.group}
    {V : Grace K R L} {δ : ℝ} {B : Side} {U : Grasp V.U B δ}

theorem price_month (W : GivenX V U) {w : SU2 → ℝ} (hw : IsCutoff w)
    {x : ℝ} (hx : 0 < x) (hD : K.top.clip.direct ≤ 1) :
    ∃ (d : ℝ) (f : ℝ → ℝ), matchedShift w d ∧ ContDiff ℝ ∞ f ∧ f 0 = 0 ∧ _root_.deriv f 0 = 0 ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i : ℕ in atTop,
      ∀ (n : ℕ) (T : Month x 1 6 2 n V W) (b : ℝ), matchedX (hat R.L x (i+1)) b →
      (∀ g : SU2, size g ≤ (T.a (i+1)).threshold → 0 < w g ∧ f (size g ^ 2) =
        Real.log (w g) - Real.log (w 1) + d/2 * size g ^ 2) ∧
      ∀ {m : Side} (p : WilsonStartup.Cell m) (o : Site m), o ∈ RG.touched p →
        (T.a (i+1)).supBounds o (RG.touched p)
          (priceCorrection SU.group f (b*(1-K.top.clip.direct)) p)
          (ε * meshSmallness R.L x i) := by
  obtain ⟨d,η,f,hη,hf,hf0,hf1,hg⟩ := price_extend hw
  obtain ⟨A,C,r,hA,hC,hr,hbound⟩ := priceCorrection_budget SU.group hf hf0 hf1 6 2
  refine ⟨d,f,price_matchedShift hη hf hf0 hf1 hg,hf,hf0,hf1,fun ε he => ?_⟩
  have hc : 0 < billX R.L := mul_pos (Gauge.slopeConstant_pos yet_one)
    (Real.log_pos (by exact_mod_cast (show 1 < R.L.val from lt_of_lt_of_le (by decide) R.coarse)))
  have hle : ∀ᶠ j : ℕ in atTop, billX R.L * j ≤ hat R.L x j :=
    Eventually.of_forall fun j => by rw [mul_comm]; exact le_add_of_nonneg_left hx.le
  have ht := (tendsto_atTop_mono' atTop hle
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)).comp (tendsto_add_atTop_nat 1)
  have hz := (scale_radius_tendsto hc hle).comp (tendsto_add_atTop_nat 1)
  have hz' := hz.pow 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at hz'
  filter_upwards [ht.eventually (price_decay hA.le hC.le he),hz.eventually (ge_mem_nhds hr),
    hz'.eventually (gt_mem_nhds hη)] with i hi hv hη'
  intro n T b hb
  have hX := hx.trans_le (crown R.L x (i+1))
  have hs := (T.boot (i+1)).1.trans (hidden_temp hX.le)
  refine ⟨fun g h => hg g ?_,?_⟩
  · rw [hs] at h
    exact (pow_le_pow_left₀ (show 0 ≤ size g from norm_nonneg _) h 2).trans_lt hη'
  intro m p o ho
  obtain ⟨_,_,_,hpow,hord⟩ := T.boot (i+1)
  have h := hbound _ hord hpow (hs.trans_le hv) p o ho (b*(1-K.top.clip.direct))
  have hb0 : 0 ≤ b := (half_pos hX).le.trans hb.1
  have hcost : |b*(1-K.top.clip.direct)| ≤ 2*hat R.L x (i+1) := by
    rw [abs_of_nonneg (mul_nonneg hb0 (sub_nonneg.mpr hD))]
    exact (mul_le_of_le_one_right hb0 (sub_le_self _ K.top.clip.quadratic_pos.le)).trans hb.2
  have hsmall := mul_le_mul_of_nonneg_left (meshSmallness_lower R.L hx i) he.le
  rw [mul_one_div] at hsmall
  refine ⟨h.1.trans ?_,fun A hA l hl ha => (h.2 A hA l hl ha).trans ?_⟩ <;>
    rw [hs] <;> exact (hi _ hcost).trans hsmall

end
end Paper.Occupied
