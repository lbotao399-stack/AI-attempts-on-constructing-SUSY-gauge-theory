import ActualSameTagArea
import ActualSameTagFlatPrice
import YM.CF.Oath.Snow
/-! Same-tag rooted reanchor price. The literal full Q row is used;
no mixed NullW. Candidate. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Oath.SameTag
open Function Filter Finset Matrix Fock Scree Prism Haro Pastry Skye
open scoped BigOperators Matrix Classical
variable {N:Side}
def manifestSame (k:ℕ)(tag:Bool)(Q:Op (Single N))(i j:Rock N):Raid (Dwell N):=
    ∑ a:SU.Slot,∑ b:SU.Slot,
      if (i,a)=(j,b) then 0 else
        Pi.single (samePair tag (i,a) (j,b)) (γD k*bow Q i j/2)
lemma tag_tariff (P:BudgetPoint)(x:Seat N)(h:ℝ)(tag:Bool)
    (i j:Single N)(hne:i≠j):
    tariff P x h (samePair tag i j)=tariff P x h (Haro.tray i j):=by
  unfold tariff
  have h₁:(samePair tag i j).card=2:=by simp [samePair,hne]
  have h₂:(Haro.tray i j).card=2:=by simp [Haro.tray]
  rw [h₁,h₂]
  congr 2
  simp [endL,samePair,Haro.tray,Finset.sup_insert,Finset.sup_singleton]
lemma manifestSame_le (P:BudgetPoint)(x:Seat N)(h:ℝ)(k:ℕ)(tag:Bool)
    (Q:Op (Single N))(i j:Rock N)(hh:0≤h):
    joinV (tariff P x h) (manifestSame k tag Q i j)≤
      joinV (tariff P x h) (manifest k Q i j)/2:=by
  unfold joinV manifestSame manifest
  simp_rw [Finset.sum_apply,Finset.mul_sum]
  rw [sum_comm]
  simp_rw [sum_comm (s:=(univ:Finset (Finset (Dwell N))))]
  rw [sum_div]
  apply sum_le_sum
  intro a _
  rw [sum_div]
  apply sum_le_sum
  intro b _
  by_cases hEq:(i,a)=(j,b)
  · simp [hEq]
    positivity
  · simp only [if_neg hEq]
    rw [show (∑ z:Finset (Dwell N),tariff P x h z *
        Pi.single (samePair tag (i,a) (j,b)) (γD k*bow Q i j/2) z)=
        tariff P x h (samePair tag (i,a) (j,b))*(γD k*bow Q i j/2) from by
          rw [sum_eq_single (samePair tag (i,a) (j,b))] <;> simp [Pi.single_apply]]
    rw [show (∑ z:Finset (Dwell N),tariff P x h z *
        Pi.single (Haro.tray (i,a) (j,b)) (γD k*bow Q i j) z)=
        tariff P x h (Haro.tray (i,a) (j,b))*(γD k*bow Q i j) from by
          rw [sum_eq_single (Haro.tray (i,a) (j,b))] <;> simp [Pi.single_apply]]
    rw [tag_tariff _ _ _ _ _ _ hEq]
    exact le_of_eq (by ring)

lemma sameMercy {N B:Side}(P0:BudgetPoint)(Q:Op (Single (mid N B)))
    (ξ h:ℝ)(k:ℕ)(tag:Bool)(hh:0≤h)
    (hv:∀ i:Single (mid N B),Tap.paidX (Haro.perk P0.power i) (fun j=>Q i j)≤ξ)
    (p:Rock (mid N B)):
    ∑ j:Rock (mid N B),joinV (tariff P0 (posG p) h) (manifestSame k tag Q p j)≤
      ((stakeH k*h^2)*(flavor*ξ))/2:=by
  refine (sum_le_sum (fun j _=>manifestSame_le P0 (posG p) h k tag Q p j hh)).trans ?_
  rw [←sum_div]
  exact div_le_div_of_nonneg_right (mercy P0 Q ξ h hv p) (by norm_num)
end YM.CF.Oath.SameTag
