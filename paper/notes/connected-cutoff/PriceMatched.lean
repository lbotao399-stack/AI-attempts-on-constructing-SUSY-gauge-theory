import CoreLocal
import PriceBudget
import PriceCorrection
import PriceExtend

/-! # Log difference on the actual healthy plaquette and its full derivative cost -/
set_option maxHeartbeats 700000
namespace Paper.Occupied
open YM YM.CF YM.WilsonStartup YM.Lattice YM.RG YM.Wilson ConnectedCutoff
open scoped ContDiff
noncomputable section

theorem priceCorrection_budget (G : Gauge) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : f 0 = 0) (hf1 : _root_.deriv f 0 = 0) (k P : ℕ) :
    ∃ A B δ : ℝ, 0 < A ∧ 0 < B ∧ 0 < δ ∧
    ∀ b : BudgetPoint, b.order = k → b.power = P → b.threshold ≤ δ →
      ∀ {n : Side} (p : WilsonStartup.Cell n) (o : Site n), o ∈ touched p → ∀ c : ℝ,
        b.supBounds o (touched p) (priceCorrection G f c p)
          (A * b.threshold ^ 4 + |c| * (B * b.threshold ^ 5)) := by
  obtain ⟨A,hA,hg⟩ := priceFace_budget G hf hf0 hf1 k P
  obtain ⟨B,δ,hB,hδ,hu,hr⟩ := residual_price G k P
  refine ⟨A,B,δ,hA,hB,hδ,fun b hk hP ht {n} p o ho c => ?_⟩
  have hs := hg b hk hP (ht.trans hu) p o ho
  have ha := hr b hP hk ht n p o ho
  refine ⟨add_nonneg hs.1 (mul_nonneg (abs_nonneg _) ha.1),fun U hU l hl hA' => ?_⟩
  rw [priceCorrection_left hf]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,Real.norm_eq_abs c]
  exact add_le_add (hs.2 U hU l hl hA')
    (mul_le_mul_of_nonneg_left (ha.2 U hU l hl hA') (abs_nonneg _))

theorem priceCorrection_ratio {w : SU2 → ℝ} {f : ℝ → ℝ} {d : ℝ}
    (D : Clip) {n : Side} (p : WilsonStartup.Cell n) (A : GaugeField n)
    (hw : IsCutoff w) (b : ℝ) {t : ℝ}
    (hg : size (plaquette A p.1 p.2.val.1 p.2.val.2) ≤ t)
    (h : ∀ g, size g ≤ t → 0 < w g ∧ f (size g ^ 2) =
      Real.log (w g) - Real.log (w 1) + d/2 * size g ^ 2) :
    coreSmooth (b-d) w (plaquette A p.1 p.2.val.1 p.2.val.2) =
      actionCutoff t b (flowAction D) (plaquette A p.1 p.2.val.1 p.2.val.2) *
      Real.exp (priceCorrection SU.group f (b*(1-D.direct)) p (portLinks A)) := by
  let g := plaquette A p.1 p.2.val.1 p.2.val.2
  obtain ⟨hwg,he⟩ := h g hg
  change coreSmooth _ _ g = actionCutoff _ _ _ g * _
  rw [actionCutoff,if_pos hg,core_flow,priceCorrection,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    priceFace,WilsonStartup.residual,port_face,port_chord]
  change coreSmooth _ _ g = _ * Real.exp (f (size g ^ 2) - _ * surplus (portLink g))
  rw [he,← Real.exp_add]
  rw [show coreSmooth (b-d) w g =
    Real.exp (-((b-d)/2)*size g ^ 2 + Real.log (w g) - Real.log (w 1)) by
      rw [Real.exp_sub,Real.exp_add,Real.exp_log hwg,Real.exp_log hw.one]; rfl]
  congr 1
  ring

end
end Paper.Occupied
