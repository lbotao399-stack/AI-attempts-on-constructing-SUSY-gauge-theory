import ActualHistoryAliasWeightMass432
/-! Actual centered odd ordinary aliases: for smooth J-1≥4,
absolute box tail is summable with one fine forward multiplier
(1+|center l_mu|), dropping extra principal pole denominator.
Not a startup j=1 Parseval proof. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1200000

theorem actualOldAliasWeightNonneg432(L j:ℕ)(l:HistAlias L):0≤actualHistAliasWeight432 L j l:=by
  unfold actualHistAliasWeight432;positivity

theorem actualOldAliasWeightMonoExponent432(L j k:ℕ)(h:k≤j)(l:HistAlias L):
    actualHistAliasWeight432 L j l≤actualHistAliasWeight432 L k l:=by
  unfold actualHistAliasWeight432
  apply Finset.prod_le_prod
  · intro i _;positivity
  · intro i _
    let x:ℝ:=(1+|actualHistAliasRealOffset432 L l i|)⁻¹
    have hx:0≤x:=by dsimp [x];positivity
    have h1:x≤1:=by dsimp [x];apply (inv_le_one₀ (by positivity)).mpr;linarith [abs_nonneg (actualHistAliasRealOffset432 L l i)]
    change x^j≤x^k
    rw [show j=k+(j-k) by omega,pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hx _) (pow_le_one₀ hx h1)

theorem actualOldAliasWeightAbsMass432(L j:ℕ)(hj:2≤j):
    ∑l:HistAlias L,actualHistAliasWeight432 L j l≤(∑' z:ℤ,actualHistIntegerWeight432 z)^4:=by
  calc
    _≤∑l:HistAlias L,actualHistAliasWeight432 L 2 l:=Finset.sum_le_sum (fun l _=>actualOldAliasWeightMonoExponent432 L j 2 hj l)
    _=∑l:HistAlias L,(actualHistAliasWeight432 L 1 l)^2:=by
      apply Finset.sum_congr rfl;intro l _
      unfold actualHistAliasWeight432
      simp only [pow_one,←Finset.prod_pow]
    _≤_:=actualHistAliasWeightMass432 L 1 (by omega)

theorem actualOldAliasWeightAxisMoment432(L j:ℕ)(hj:1≤j)(l:HistAlias L)(μ:Fin 4):
    (1+|actualHistAliasRealOffset432 L l μ|)*actualHistAliasWeight432 L j l≤
      actualHistAliasWeight432 L (j-1) l:=by
  let x:=fun i:Fin 4=>(1+|actualHistAliasRealOffset432 L l i|)⁻¹
  have hx:∀i,0≤x i:=by intro i;dsimp [x];positivity
  have hx1:∀i,x i≤1:=by
    intro i;dsimp [x];apply (inv_le_one₀ (by positivity)).mpr;linarith [abs_nonneg (actualHistAliasRealOffset432 L l i)]
  have hprod:(1+|actualHistAliasRealOffset432 L l μ|)*(∏i:Fin 4,x i)≤1:=by
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ μ)]
    have hi:(1+|actualHistAliasRealOffset432 L l μ|)*x μ=1:=by dsimp [x];field_simp [show 1+|actualHistAliasRealOffset432 L l μ|≠0 by positivity]
    rw [show (1+|actualHistAliasRealOffset432 L l μ|)*((∏i∈Finset.univ.erase μ,x i)*x μ)=
      ((1+|actualHistAliasRealOffset432 L l μ|)*x μ)*(∏i∈Finset.univ.erase μ,x i) by ring,hi,one_mul]
    exact Finset.prod_le_one (fun i _=>hx i) (fun i _=>hx1 i)
  have hnon:0≤∏i:Fin 4,x i^(j-1):=Finset.prod_nonneg (fun i _=>pow_nonneg (hx i) _)
  change (1+|actualHistAliasRealOffset432 L l μ|)*(∏i:Fin 4,x i^j)≤∏i:Fin 4,x i^(j-1)
  rw [show j=(j-1)+1 by omega]
  simp only [pow_add,pow_one,Nat.add_sub_cancel,Finset.prod_mul_distrib]
  calc
    _=((1+|actualHistAliasRealOffset432 L l μ|)*(∏i:Fin 4,x i))*(∏i:Fin 4,x i^(j-1)):=by ring
    _≤_:=by simpa using mul_le_mul_of_nonneg_right hprod hnon

theorem actualOldAliasWeightAxisMomentMass432(L j:ℕ)(hj:3≤j)(μ:Fin 4):
    ∑l:HistAlias L,(1+|actualHistAliasRealOffset432 L l μ|)*actualHistAliasWeight432 L j l≤
      (∑' z:ℤ,actualHistIntegerWeight432 z)^4:=by
  exact (Finset.sum_le_sum (fun l _=>actualOldAliasWeightAxisMoment432 L j (by omega) l μ)).trans
    (actualOldAliasWeightAbsMass432 L (j-1) (by omega))
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldAliasWeightAbsMass432
#print axioms Step17Source.Occupied.HardTwo.actualOldAliasWeightAxisMomentMass432
