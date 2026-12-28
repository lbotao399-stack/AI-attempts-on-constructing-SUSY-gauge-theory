import XuGap.NativeActualSmoothBand947
namespace XuGap.NativeBandNegation947
noncomputable section
open scoped BigOperators
open Finset Real XuGap.NativeSmoothBandRealDenom947 XuGap.NativeSmoothBandAlias947
open XuGap.NativeSmoothBandAliasSum947 XuGap.NativeSmoothBandVector947
open XuGap.NativeActualSmoothBand947 XuGap.NativeOverlapGradientSymbol947

theorem alias_mem_neg (k:ℕ) (r:Alias): -r∈centeredAliases k↔r∈centeredAliases k:=by
  simp only [centeredAliases,Fintype.mem_piFinset,Finset.mem_Icc,Pi.neg_apply]
  constructor <;> intro h i <;> specialize h i <;> omega

theorem aliasArg_neg (M:ℕ) (p:Momentum) (r:Alias):
    aliasArg M (-p) (-r)= -aliasArg M p r:=by
  funext i
  simp [aliasArg]
  ring

theorem boxFactor_even (M:ℕ) (q:ℝ):boxFactor M (-q)=boxFactor M q:=by
  by_cases h:q=0
  · simp [h]
  · unfold boxFactor
    rw [if_neg (neg_ne_zero.mpr h),if_neg h]
    rw [show (M:ℝ)*(-q)/2= -((M:ℝ)*q/2) by ring,show -q/2= -(q/2) by ring,
      Real.sin_neg,Real.sin_neg,mul_neg,neg_div_neg_eq]

theorem boxProduct_neg (M:ℕ) (q:Momentum):boxProduct M (-q)=boxProduct M q:=by
  unfold boxProduct
  simp_rw [Pi.neg_apply,boxFactor_even]

theorem wilson_neg (q:Momentum):wilsonOmega (-q)=wilsonOmega q ∧ wilsonW (-q)=wilsonW q:=by
  have hw:wilsonW (-q)=wilsonW q:=by unfold wilsonW wilsonT wilsonZ;simp
  exact ⟨by unfold wilsonOmega wilsonS2;rw [hw];simp,hw⟩

theorem graphTerm_neg (M:ℕ) (p:Momentum) (r:Alias) (i:Fin 4):
    graphTerm M (-p) (-r) i= -graphTerm M p r i:=by
  unfold graphTerm
  rw [aliasArg_neg,boxProduct_neg,(wilson_neg _).1,(wilson_neg _).2]
  simp [Pi.neg_apply,Real.sin_neg,neg_div,mul_neg]

/-- Exact all-momentum reversal of the actual smooth native width,
including the centered alias permutation at every odd M. -/
theorem smoothBandWidth_neg (k:ℕ) (p:Momentum):
    smoothBandWidth k (-p)= -smoothBandWidth k p:=by
  classical
  funext i
  unfold smoothBandWidth smoothGraphVector
  change (∑ r∈centeredAliases k,graphTerm (2*k+1) (-p) r i)= -(∑ r∈centeredAliases k,graphTerm (2*k+1) p r i)
  have he:(∑ r∈centeredAliases k,graphTerm (2*k+1) (-p) r i)=
      ∑ r∈centeredAliases k,graphTerm (2*k+1) (-p) (-r) i:=by
    symm
    apply Finset.sum_bij (fun r _=>-r)
    · intro r hr;exact (alias_mem_neg k r).mpr hr
    · intro a _ b _ hab;exact neg_injective hab
    · intro r hr;exact ⟨-r,(alias_mem_neg k r).mpr hr,neg_neg r⟩
    · intro r _;rfl
  rw [he]
  simp_rw [graphTerm_neg,Finset.sum_neg_distrib]

end
end XuGap.NativeBandNegation947
#print axioms XuGap.NativeBandNegation947.alias_mem_neg
#print axioms XuGap.NativeBandNegation947.aliasArg_neg
#print axioms XuGap.NativeBandNegation947.boxFactor_even
#print axioms XuGap.NativeBandNegation947.boxProduct_neg
#print axioms XuGap.NativeBandNegation947.wilson_neg
#print axioms XuGap.NativeBandNegation947.graphTerm_neg
#print axioms XuGap.NativeBandNegation947.smoothBandWidth_neg
