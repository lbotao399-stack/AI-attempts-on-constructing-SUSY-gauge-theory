import ActualOldNativeTUniformOldHistory432
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
theorem actualOldFineComplementAliasRadiusWeight432 (L J:ℕ)(hJ:1≤J)(l:HistAlias L):
    actualOldNativeAliasRadius432 L l*actualHistAliasWeight432 L J l≤
      3*actualHistAliasWeight432 L (J-1) l:=by
  let f:Fin 4→ℝ:=fun i=>1+|actualHistAliasRealOffset432 L l i|
  let P:=∏i:Fin 4,f i
  have hf:∀i,1≤f i:=by intro i; dsimp [f]; linarith [abs_nonneg (actualHistAliasRealOffset432 L l i)]
  have hp:1≤P:=by
    dsimp [P]
    simpa using (Finset.prod_le_prod (f:=fun _:Fin 4=>(1:ℝ)) (g:=f)
      (fun _ _=>zero_le_one) (fun i _=>hf i))
  have hP:0<P:=lt_of_lt_of_le zero_lt_one hp
  have hi (i:Fin 4):|actualHistAliasRealOffset432 L l i|≤P:=by
    have hh:f i≤P:=by
      have h:=Finset.prod_le_prod (s:=Finset.univ) (f:=fun j:Fin 4=>if j=i then f i else 1) (g:=f)
        (fun j _=>by split <;> linarith [hf i])
        (fun j _=>by split <;> rename_i h <;> simp_all)
      simpa using h
    dsimp [f] at hh
    linarith
  have hs:actualHistAliasSquare432 L l≤4*P^2:=by
    unfold actualHistAliasSquare432
    calc
      _≤∑i:Fin 4,P^2:=Finset.sum_le_sum (fun i _=>by
        rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hi i) _)
      _=_:=by simp [nsmul_eq_mul]
  have hr:actualOldNativeAliasRadius432 L l≤3*P:=by
    unfold actualOldNativeAliasRadius432
    apply (Real.sqrt_le_left (by positivity)).mpr
    nlinarith [sq_nonneg (P-1),mul_nonneg (sub_nonneg.mpr hp) (add_nonneg hP.le zero_le_one)]
  have he (k:ℕ):actualHistAliasWeight432 L k l=(P⁻¹)^k:=by
    unfold actualHistAliasWeight432
    rw [Finset.prod_pow]
    congr 1
    dsimp [P,f]
    rw [Finset.prod_inv_distrib]
  rw [he J,he (J-1)]
  calc
    _≤(3*P)*(P⁻¹)^J:=mul_le_mul_of_nonneg_right hr (pow_nonneg (inv_nonneg.mpr hP.le) _)
    _=_:=by
      rw [show J=J-1+1 by omega,pow_add,pow_one]
      calc
        _=3*(P*P⁻¹)*(P⁻¹)^(J-1):=by ring
        _=_:=by rw [mul_inv_cancel₀ hP.ne',mul_one]; congr 2 <;> omega
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFineComplementAliasRadiusWeight432
