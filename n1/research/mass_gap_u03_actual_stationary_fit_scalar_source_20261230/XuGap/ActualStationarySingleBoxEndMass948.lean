import XuGap.ActualStationarySingleBoxAlias948

/-! The original Ends(7) single-box alias coefficients have both a
uniform absolute mass and the square moment needed for the first
fine forward difference, including the principal slot. No L^4
alias count is introduced. -/
noncomputable section
namespace XuGap.ActualStationarySingleBoxEndMass948
open scoped BigOperators
open XuGap.ActualStationaryOpenAliasMajorant948
open XuGap.ActualStationarySingleBoxAlias948
local notation "Ix" => Fin 4→ℤ

theorem prod_decay_eq (r:Ix):1/(aliasProd r)^2=∏ i,decay (r i):=by
  unfold aliasProd decay
  rw [←Finset.prod_pow]
  rw [Finset.prod_div_distrib]
  simp

def squareAliasMass :ℝ:=∑' r:Ix,∏ i,decay (r i)

theorem single_box_end_square {E:Type*}[NormedAddCommGroup E]
    (S:Finset Ix) (f:Ix→E) (K L:ℝ)(hK:0≤K)(hL:0<L)
    (h:∀ r∈S,‖f r‖≤K*Real.sqrt L/((1+aliasDist r)*aliasProd r)):
    ∑ r∈S,‖f r‖^2≤K^2*L*squareAliasMass:=by
  have hlocal (r:Ix)(hr:r∈S):‖f r‖^2≤K^2*L*(∏ i,decay (r i)):=by
    have hd:0≤aliasDist r:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
    have hp:0<aliasProd r:=lt_of_lt_of_le (by positivity:0<1+aliasDist r) (aliasProd_ge r)
    have hD:aliasProd r≤(1+aliasDist r)*aliasProd r:=by nlinarith [mul_nonneg hd hp.le]
    have hh:= (h r hr).trans (div_le_div_of_nonneg_left (by positivity:0≤K*Real.sqrt L) hp hD)
    calc
      _≤(K*Real.sqrt L/aliasProd r)^2:=pow_le_pow_left₀ (norm_nonneg _) hh _
      _=K^2*L*(∏ i,decay (r i)):=by
        rw [←prod_decay_eq,div_pow,mul_pow,Real.sq_sqrt hL.le]
        ring
  have hh:=Finset.sum_le_sum hlocal
  rw [←Finset.mul_sum] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left ((product_decay_summable 4).sum_le_tsum S
    (fun r _=>Finset.prod_nonneg (fun _ _=>decay_nonneg _))) (by positivity))

theorem single_box_end_difference_square {E:Type*}[NormedAddCommGroup E]
    (S:Finset Ix) (f:Ix→E) (b:Ix→ℝ) (K D L:ℝ)(_hK:0≤K)(hD:0≤D)(hL:0<L)
    (h:∀ r∈S,‖f r‖≤K*Real.sqrt L/((1+aliasDist r)*aliasProd r))
    (hb:∀ r∈S,|b r|≤D*(1+aliasDist r)/L):
    ∑ r∈S,(|b r| *‖f r‖)^2≤K^2*D^2/L*squareAliasMass:=by
  have hlocal (r:Ix)(hr:r∈S):(|b r| *‖f r‖)^2≤K^2*D^2/L*(∏ i,decay (r i)):=by
    have hd:0≤aliasDist r:=Finset.sum_nonneg (fun _ _=>abs_nonneg _)
    have hp:0<aliasProd r:=lt_of_lt_of_le (by positivity:0<1+aliasDist r) (aliasProd_ge r)
    have hh:=mul_le_mul (hb r hr) (h r hr) (norm_nonneg _) (by positivity)
    have hid:D*(1+aliasDist r)/L*(K*Real.sqrt L/((1+aliasDist r)*aliasProd r))=K*D*Real.sqrt L/(L*aliasProd r):=by
      field_simp [hL.ne',hp.ne',show 1+aliasDist r≠0 by positivity]
      ring
    rw [hid] at hh
    calc
      _≤(K*D*Real.sqrt L/(L*aliasProd r))^2:=pow_le_pow_left₀ (by positivity) hh _
      _=K^2*D^2/L*(∏ i,decay (r i)):=by
        rw [←prod_decay_eq,div_pow,mul_pow,mul_pow,Real.sq_sqrt hL.le,mul_pow]
        field_simp [hL.ne',hp.ne']
        ring
  have hh:=Finset.sum_le_sum hlocal
  rw [←Finset.mul_sum] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left ((product_decay_summable 4).sum_le_tsum S
    (fun r _=>Finset.prod_nonneg (fun _ _=>decay_nonneg _))) (by positivity))

end XuGap.ActualStationarySingleBoxEndMass948
end
#print axioms XuGap.ActualStationarySingleBoxEndMass948.prod_decay_eq
#print axioms XuGap.ActualStationarySingleBoxEndMass948.single_box_end_square
#print axioms XuGap.ActualStationarySingleBoxEndMass948.single_box_end_difference_square
