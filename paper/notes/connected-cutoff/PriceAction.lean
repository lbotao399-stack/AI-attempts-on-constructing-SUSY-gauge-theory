import PriceSigned
import FlowAction

/-! # Exact exponent before summing the forced gas -/
set_option maxHeartbeats 850000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.RG YM.Wilson YM.WilsonStartup
open YM.WilsonStartup.Start YM.WilsonStartup.Design ConnectedCutoff
open scoped Classical
noncomputable section
variable {G : Gauge} {n : Side} {D : Clip} {a : BudgetPoint}

/-- The face residual in the signed family cancels the one in the
channel decomposition, including next to a flag. -/
theorem priceSheet_split (f : ℝ → ℝ) (D : Clip) (a : BudgetPoint) (b : ℝ)
    (U : Config G n) :
    (priceSheet G n f (b*(1-D.direct))).additive a U =
      b * share * bulk D * (∑ i : Key n, RG.masked a.threshold i.skin i.accrual U) -
        ∑ p : WilsonStartup.Cell n, RG.masked a.threshold (touched p) (priceFace G f p) U := by
  rw [priceSheet_additive,← priceKey_sum (fun p => RG.masked a.threshold (touched p) (priceFace G f p) U),
      Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Key.accrual_def,Key.skin_positive]
  by_cases h : Healthy a.threshold (touched i.positive) U
  · rw [RG.masked_eq _ _ _ _ h,RG.masked_eq _ _ _ _ h,RG.masked_eq _ _ _ _ h]
    simp only [priceCorrection,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,bulk]
    ring
  rw [RG.masked_ne _ _ _ _ h,RG.masked_ne _ _ _ _ h,RG.masked_ne _ _ _ _ h]
  ring

theorem price_action (f : ℝ → ℝ) (a : BudgetPoint) (hD : D.direct ≤ 1)
    (b : ℝ) (U : Config G n) :
    -(Design.top G D).inChannels D a b U - (priceSheet G n f (b*(1-D.direct))).additive a U +
        -b * (share * ∑ i : Key n, Key.owed D a i U) =
      -b * energy U + ∑ p : WilsonStartup.Cell n,
        RG.masked a.threshold (touched p) (priceFace G f p) U := by
  rw [priceSheet_split]
  linarith only [channel_split D a U hD b]

theorem price_no_flags (t : ℝ) (U : Config G n) :
    flags t U = ∅ ↔ ∀ p : WilsonStartup.Cell n, G.chord (faceValue U p) ≤ t := by
  refine ⟨fun h p => healthy_chord p U (by simp [Healthy,h]),fun h => ?_⟩
  ext x
  simp only [flags_spec,Finset.notMem_empty,iff_false]
  rintro ⟨p,_,hp⟩
  exact (not_lt.mpr (h p)) hp

theorem price_channels (hD : Decent D a) (b : ℝ) (U : Config SU.group n)
    (h : flags a.threshold U = ∅) :
    (Design.top SU.group D).inChannels D a b U = b * bareGauge D U := by
  have he := price_action (fun _ => 0) a hD.direct b U
  rw [← charge_sum D a hD U,h] at he
  have hp : parts a (∅ : Support n) = ∅ := by simp [parts,Ac.Parts]
  have hz (p : WilsonStartup.Cell n) :
      RG.masked a.threshold (touched p) (priceFace SU.group (fun _ => 0) p) U = 0 :=
    masked_zero ..
  rw [hp,Finset.sum_empty,mul_zero,add_zero,priceSheet_unmasked _ _ _ _ h] at he
  simp only [hz,Finset.sum_const_zero,add_zero,priceCorrection,Pi.sub_apply,Pi.smul_apply,
    priceFace,zero_sub,smul_eq_mul,Finset.sum_neg_distrib,← Finset.mul_sum] at he
  rw [bareGauge,bare_conjugate,add_self_div_two]
  unfold bareRen bulk
  rw [← Finset.mul_sum]
  linarith only [he]

end
end Paper.Occupied
