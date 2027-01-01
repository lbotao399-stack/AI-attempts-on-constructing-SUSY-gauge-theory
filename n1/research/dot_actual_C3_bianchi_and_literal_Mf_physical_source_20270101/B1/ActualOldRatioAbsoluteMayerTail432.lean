import ActualOldRatioOriginalAbsoluteCofinalSum432

/-! Absolute finite optional ratio Mayer expansion, preserving
each original label and avoiding cancellation in the source
bound. The single complex exp-series norm estimate is stated
as its exact scalar theorem; no Gaussian independence.
Source-only. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section
variable {Label:Type}[DecidableEq Label](S T:Finset Label)(a:Label→ℂ)

def actualOldRatioAbsoluteMayer432(l:Label):ℝ:=‖Complex.exp(a l)-1‖

theorem actualOldRatioAbsoluteMayerOneLeExp432(l:Label)
    (h:actualOldRatioAbsoluteMayer432 a l≤Real.exp ‖a l‖-1):
    1+actualOldRatioAbsoluteMayer432 a l≤Real.exp ‖a l‖:=by linarith

variable (hExp:∀l,actualOldRatioAbsoluteMayer432 a l≤Real.exp ‖a l‖-1)

theorem actualOldRatioAbsoluteSubsetProduct432:
    (∑U∈S.powerset,∏l∈U,actualOldRatioAbsoluteMayer432 a l)≤
      Real.exp (∑l∈S,‖a l‖):=by
  rw [←Finset.prod_one_add]
  rw [Real.exp_sum]
  exact Finset.prod_le_prod (fun l _=>by unfold actualOldRatioAbsoluteMayer432;positivity)
    (fun l _=>actualOldRatioAbsoluteMayerOneLeExp432 a l (hExp l))

/-- Exact nonempty omitted-tail absolute subset contribution
for two disjoint finite actual label sets S (retained) and T
(omitted), with one full product of numerical absolute
factors before the original actual integration. -/
theorem actualOldRatioAbsoluteSubsetTail432:
    (∏l∈S,(1+actualOldRatioAbsoluteMayer432 a l))*
      ((∏l∈T,(1+actualOldRatioAbsoluteMayer432 a l))-1)≤
      (∑l∈T,‖a l‖)*Real.exp ((∑l∈S,‖a l‖)+(∑l∈T,‖a l‖)):=by
  have hS:0≤∏l∈S,(1+actualOldRatioAbsoluteMayer432 a l):=
    Finset.prod_nonneg (fun l _=>by unfold actualOldRatioAbsoluteMayer432;positivity)
  have hT:1≤∏l∈T,(1+actualOldRatioAbsoluteMayer432 a l):=
    Finset.one_le_prod (fun l _=>by unfold actualOldRatioAbsoluteMayer432;positivity)
  have hb (V:Finset Label):
      (∏l∈V,(1+actualOldRatioAbsoluteMayer432 a l))≤Real.exp (∑l∈V,‖a l‖):=by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod (fun l _=>by unfold actualOldRatioAbsoluteMayer432;positivity)
      (fun l _=>actualOldRatioAbsoluteMayerOneLeExp432 a l (hExp l))
  let q:=∑l∈T,‖a l‖
  have hq:0≤q:=by unfold q; positivity
  have htail:Real.exp q-1≤q*Real.exp q:=by
    have hn:=Real.add_one_le_exp (-q)
    rw [Real.exp_neg] at hn
    have hh:=mul_le_mul_of_nonneg_right hn (Real.exp_pos q).le
    rw [inv_mul_cancel₀ (Real.exp_ne_zero _)] at hh
    nlinarith
  calc
    _≤Real.exp (∑l∈S,‖a l‖)*(Real.exp q-1):=
      mul_le_mul (hb S) (sub_le_sub_right (hb T) 1) (sub_nonneg.mpr hT) (Real.exp_pos _).le
    _≤Real.exp (∑l∈S,‖a l‖)*(q*Real.exp q):=
      mul_le_mul_of_nonneg_left htail (Real.exp_pos _).le
    _=_:=by rw [Real.exp_add];unfold q;ring

end
end Step17Source.Occupied.Marked
