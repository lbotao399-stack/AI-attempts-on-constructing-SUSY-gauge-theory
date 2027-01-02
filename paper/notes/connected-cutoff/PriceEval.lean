import PriceAction
import PriceGas
import PriceProfile

/-! # The full Wilson factor as an RG.Rep, including beyond the moving wall -/
set_option maxHeartbeats 950000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.RG YM.Wilson YM.WilsonStartup
open YM.WilsonStartup.Start ConnectedCutoff
open scoped Classical
noncomputable section
variable {D : Clip} {a : BudgetPoint} {f r : ℝ → ℝ} {w : SU2 → ℝ} {d : ℝ}
variable {N : ℕ+}

/-- Zero vacuum constant. The removed constant is restored in price_eval. -/
def priceRep (D : Clip) (a : BudgetPoint) (b : ℝ) (A : Activities SU.group N) : Rep SU.group N :=
  ⟨Design.top SU.group D,D,A,a,b,0⟩

theorem price_join (A : GaugeField N) (hw : IsCutoff w)
    (hr : ∀ g : SU2, r (size g ^ 2) = Real.exp (d/2 * size g ^ 2) * w g / w 1)
    (h : ∀ g, size g ≤ a.threshold → 0 < w g ∧ f (size g ^ 2) =
      Real.log (w g) - Real.log (w 1) + d/2 * size g ^ 2) :
    Real.exp (∑ p : WilsonStartup.Cell N, RG.masked a.threshold (touched p)
        (priceFace SU.group f p) (portLinks A)) *
      priceAttach r (flags a.threshold (portLinks A)) (portLinks A) =
      ∏ p : WilsonStartup.Cell N, r (SU.group.chord (faceValue (portLinks A) p) ^ 2) := by
  rw [Real.exp_sum,priceAttach,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases hp : Healthy a.threshold (touched p) (portLinks A)
  · have hg := healthy_chord p (portLinks A) hp
    rw [port_face_chord] at hg
    obtain ⟨hwg,he⟩ := h _ hg
    rw [RG.masked_eq _ _ _ _ hp,if_pos (show Disjoint (touched p) (flags a.threshold (portLinks A)) from hp),mul_one,priceFace,port_face_chord,he,
      Real.exp_add,Real.exp_sub,Real.exp_log hwg,Real.exp_log hw.one,hr]
    ring
  rw [RG.masked_ne _ _ _ _ hp,if_neg (show ¬ Disjoint (touched p) (flags a.threshold (portLinks A)) from hp),Real.exp_zero,one_mul]

theorem price_eval (A : GaugeField N) (hw : IsCutoff w) (hD : Decent D a) (b : ℝ)
    (hr : ∀ g : SU2, r (size g ^ 2) = Real.exp (d/2 * size g ^ 2) * w g / w 1)
    (h : ∀ g, size g ≤ a.threshold → 0 < w g ∧ f (size g ^ 2) =
      Real.log (w g) - Real.log (w 1) + d/2 * size g ^ 2) :
    wilsonWeight (b-d) w A =
      (Real.exp (b-d) * w 1) ^ Fintype.card (WilsonStartup.Cell N) *
        (priceRep D a b (pricePackets SU.group N f r D a b)).eval (portLinks A) := by
  rw [← price_core_product (b-d) hw A,price_profile_product hr]
  apply congrArg (_ * ·)
  change _ = Real.exp (0 * _ - (Design.top SU.group D).inChannels D a b (portLinks A) -
    (priceSheet SU.group N f (b*(1-D.direct))).additive a (portLinks A)) *
    (pricePackets SU.group N f r D a b).gas a (portLinks A)
  rw [zero_mul,zero_sub,pricePackets_gas f r hD,← mul_assoc,← Real.exp_add,
    price_action f a hD.direct,Real.exp_add,mul_assoc,price_join A hw hr h]

theorem price_sheet_eval (A : GaugeField (N*2)) (hw : IsCutoff w) (hD : Decent D a) (b : ℝ)
    (h : ∀ g, size g ≤ a.threshold → 0 < w g ∧ f (size g ^ 2) =
      Real.log (w g) - Real.log (w 1) + d/2 * size g ^ 2) :
    (collar N a.threshold).indicator (wilsonWeight (b-d) w) A =
      (Real.exp (b-d) * w 1) ^ Fintype.card (WilsonStartup.Cell (N*2)) *
        (priceRep D a b (priceSheet SU.group (N*2) f (b*(1-D.direct)))).eval (portLinks A) := by
  have he := (price_no_flags a.threshold (portLinks A)).trans (faceMask_iff A a.threshold)
  unfold Rep.eval Rep.exponent priceRep
  dsimp only
  by_cases hp : flags a.threshold (portLinks A) = ∅
  · rw [Set.indicator_of_mem (he.mp hp),price_wilson_collar D A hw b (he.mp hp) h,
      Activities.gas_one _ _ hp,priceSheet_unmasked _ _ _ _ hp,price_channels hD _ _ hp,
      mul_one,zero_mul,zero_sub,sub_neg_eq_add]
  rw [Set.indicator_of_notMem (mt he.mpr hp),priceSheet_gas_off _ _ _ _ hp,mul_zero,mul_zero]


theorem price_hard_eval (A : GaugeField (N*2)) (hD : Decent D a) (b : ℝ) :
    wilsonWeight 0 (actionCutoff a.threshold b (flowAction D)) A =
      (priceRep D a b (priceSheet SU.group (N*2) 0 0)).eval (portLinks A) := by
  rw [bare_weight]
  unfold Rep.eval Rep.exponent priceRep
  dsimp only
  split
  · next hp =>
      have h := (price_no_flags a.threshold (portLinks A)).mpr hp
      rw [Activities.gas_one _ _ h,priceSheet_unmasked _ _ _ _ h,price_channels hD _ _ h]
      simp [priceCorrection,priceFace]
  next hp =>
    have h := mt (price_no_flags a.threshold (portLinks A)).mp hp
    rw [priceSheet_gas_off _ _ _ _ h,mul_zero]

end
end Paper.Occupied
