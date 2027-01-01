import ActualHistoryAliasBoxDecay432
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The actual four-axis centered alias has an injective
integer-offset roster; its common box square weight sum is
bounded by one fixed p-series mass, not a P^4 count. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualHistIntegerWeight432 (z:ℤ):ℝ:=1/(1+|(z:ℝ)|)^2

theorem actualHistIntegerWeightSummable432:Summable actualHistIntegerWeight432:=by
  have hP:Summable (fun z:ℤ=>1/|(z:ℝ)+1/2|^(2:ℝ)):=
    (Real.summable_one_div_int_add_rpow (1/2) 2).mpr (by norm_num)
  apply Summable.of_nonneg_of_le (fun z=>by unfold actualHistIntegerWeight432; positivity) _ hP
  intro z
  have hz:(z:ℝ)+1/2≠0:=by
    intro h
    have hz':(2*z+1:ℤ)=0:=by exact_mod_cast (show 2*(z:ℝ)+1=0 by linarith)
    omega
  rw [Real.rpow_two]
  unfold actualHistIntegerWeight432
  apply one_div_le_one_div_of_le (sq_pos_of_ne_zero (abs_ne_zero.mpr hz))
  apply pow_le_pow_left₀ (abs_nonneg _)
  calc
    _≤|(z:ℝ)|+|(1/2:ℝ)|:=abs_add_le _ _
    _≤_:=by norm_num; linarith

def actualHistOffset1D432 (P:ℕ)(j:Fin P):ℤ:=
  j.val-(((P-1)/2:ℕ):ℤ)

theorem actualHistOffset1DInjective432 (P:ℕ):Function.Injective (actualHistOffset1D432 P):=by
  intro a b h
  apply Fin.ext
  unfold actualHistOffset1D432 at h
  omega

theorem actualHistOneAxisWeightMass432 (P:ℕ):
    (∑j:Fin P,actualHistIntegerWeight432 (actualHistOffset1D432 P j))≤
      ∑' z:ℤ,actualHistIntegerWeight432 z:=by
  classical
  have he:∑j:Fin P,actualHistIntegerWeight432 (actualHistOffset1D432 P j)=
      ∑z ∈ Finset.univ.image (actualHistOffset1D432 P),actualHistIntegerWeight432 z:=by
    symm
    exact Finset.sum_image (fun a _ b _ h=>actualHistOffset1DInjective432 P h)
  rw [he]
  exact actualHistIntegerWeightSummable432.sum_le_tsum _
    (fun z _=>by unfold actualHistIntegerWeight432; positivity)

theorem actualHistAliasWeightSquareCap432 (P J:ℕ)(hJ:1≤J)(l:HistAlias P):
    actualHistAliasWeight432 P J l^2≤
      ∏i:Fin 4,actualHistIntegerWeight432 (actualHistOffset1D432 P (l i)):=by
  unfold actualHistAliasWeight432
  rw [←Finset.prod_pow]
  apply Finset.prod_le_prod
  · intro i _; positivity
  · intro i _
    let x:ℝ:=(1+|(actualHistOffset1D432 P (l i):ℝ)|)⁻¹
    have hx:0≤x:=by dsimp [x]; positivity
    have hx1:x≤1:=by dsimp [x]; apply (inv_le_one₀ (by positivity)).mpr; linarith [abs_nonneg ((actualHistOffset1D432 P (l i):ℝ))]
    change (x^J)^2≤actualHistIntegerWeight432 (actualHistOffset1D432 P (l i))
    rw [←pow_mul]
    have hpow:x^(J*2)≤x^2:=by
      rw [show J*2=2+(J*2-2) by omega,pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hx _) (pow_le_one₀ hx hx1)
    simpa [x,actualHistIntegerWeight432,one_div,inv_pow] using hpow

/-- Actual finite four-axis alias mass, factorized exactly. -/
theorem actualHistAliasWeightMass432 (P J:ℕ)(hJ:1≤J):
    (∑l:HistAlias P,actualHistAliasWeight432 P J l^2)≤
      (∑' z:ℤ,actualHistIntegerWeight432 z)^4:=by
  classical
  calc
    _≤∑l:HistAlias P,∏i:Fin 4,actualHistIntegerWeight432 (actualHistOffset1D432 P (l i)):=
      Finset.sum_le_sum (fun l _=>actualHistAliasWeightSquareCap432 P J hJ l)
    _=(∑j:Fin P,actualHistIntegerWeight432 (actualHistOffset1D432 P j))^4:=by
      simpa [HistAlias,Finset.prod_const] using
        (Finset.sum_prod_piFinset (ι:=Fin 4) (Finset.univ:Finset (Fin P))
          (fun _ j=>actualHistIntegerWeight432 (actualHistOffset1D432 P j)))
    _≤_:=pow_le_pow_left₀ (Finset.sum_nonneg (fun j _=>by unfold actualHistIntegerWeight432; positivity))
      (actualHistOneAxisWeightMass432 P) 4

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistAliasWeightMass432
