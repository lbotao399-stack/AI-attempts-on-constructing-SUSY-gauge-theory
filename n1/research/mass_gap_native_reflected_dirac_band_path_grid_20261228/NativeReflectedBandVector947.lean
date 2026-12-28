import XuGap.NativeActualSmoothBand947
namespace XuGap.NativeReflectedBandVector947
noncomputable section
open scoped BigOperators
open Finset Real XuGap.NativeSmoothBandRealDenom947 XuGap.NativeSmoothBandAlias947
open XuGap.NativeSmoothBandAliasSum947 XuGap.NativeSmoothBandVector947
open XuGap.NativeActualSmoothBand947 XuGap.NativeOverlapGradientSymbol947

def reflMom (p:Momentum):Momentum:=fun i=>if i=2 then -p i else p i
def reflAlias (r:Alias):Alias:=fun i=>if i=2 then -r i else r i

theorem reflMom_involution (p:Momentum):reflMom (reflMom p)=p:=by
  funext i
  by_cases h:i=2 <;> simp [reflMom,h]

theorem reflAlias_involution (r:Alias):reflAlias (reflAlias r)=r:=by
  funext i
  by_cases h:i=2 <;> simp [reflAlias,h]

theorem reflAlias_mem (k:ℕ) (r:Alias):
    reflAlias r∈centeredAliases k↔r∈centeredAliases k:=by
  simp only [centeredAliases,Fintype.mem_piFinset,Finset.mem_Icc]
  constructor <;> intro h i <;> specialize h i <;> by_cases h2:i=2 <;>
    simp only [reflAlias,h2,if_true,if_false] at * <;> omega

theorem aliasArg_reflect (M:ℕ) (p:Momentum) (r:Alias):
    aliasArg M (reflMom p) (reflAlias r)=reflMom (aliasArg M p r):=by
  funext i
  by_cases h:i=2
  · simp [aliasArg,reflMom,reflAlias,h]
    ring
  · simp [aliasArg,reflMom,reflAlias,h]

theorem box_even (M:ℕ) (q:ℝ):boxFactor M (-q)=boxFactor M q:=by
  by_cases h:q=0
  · simp [h]
  · unfold boxFactor
    rw [if_neg (neg_ne_zero.mpr h),if_neg h]
    rw [show (M:ℝ)*(-q)/2= -((M:ℝ)*q/2) by ring,show -q/2= -(q/2) by ring,
      Real.sin_neg,Real.sin_neg,mul_neg,neg_div_neg_eq]

theorem boxProduct_reflect (M:ℕ) (p:Momentum):boxProduct M (reflMom p)=boxProduct M p:=by
  unfold boxProduct
  apply Finset.prod_congr rfl
  intro i _
  by_cases h:i=2 <;> simp [reflMom,h,box_even]

theorem wilson_reflect (p:Momentum):
    wilsonOmega (reflMom p)=wilsonOmega p ∧ wilsonW (reflMom p)=wilsonW p:=by
  have ht:wilsonT (reflMom p)=wilsonT p:=by
    unfold wilsonT
    apply Finset.sum_congr rfl
    intro i _
    by_cases h:i=2 <;> simp [wilsonZ,reflMom,h,Real.cos_neg]
  have hs:wilsonS2 (reflMom p)=wilsonS2 p:=by
    unfold wilsonS2
    apply Finset.sum_congr rfl
    intro i _
    by_cases h:i=2 <;> simp [reflMom,h,Real.sin_neg]
  have hw:wilsonW (reflMom p)=wilsonW p:=by unfold wilsonW;rw [ht]
  exact ⟨by unfold wilsonOmega;rw [hw,hs],hw⟩

theorem graphTerm_reflect (M:ℕ) (p:Momentum) (r:Alias) (i:Fin 4):
    graphTerm M (reflMom p) (reflAlias r) i=
      if i=2 then -graphTerm M p r i else graphTerm M p r i:=by
  unfold graphTerm
  rw [aliasArg_reflect,boxProduct_reflect,(wilson_reflect _).1,(wilson_reflect _).2]
  by_cases h:i=2 <;> simp [reflMom,h,Real.sin_neg,neg_div, mul_neg]

/-- Reflection of exactly one actual momentum axis. The same centered
integer alias roster is permuted by coordinate negation; no continuum
approximation or generic parity assumption for the native symbol. -/
theorem smoothBandWidth_reflect (k:ℕ) (p:Momentum):
    smoothBandWidth k (reflMom p)=reflMom (smoothBandWidth k p):=by
  classical
  funext i
  unfold smoothBandWidth smoothGraphVector
  have he:(∑ r∈centeredAliases k,graphTerm (2*k+1) (reflMom p) r i)=
      ∑ r∈centeredAliases k,graphTerm (2*k+1) (reflMom p) (reflAlias r) i:=by
    symm
    apply Finset.sum_bij (fun r _=>reflAlias r)
    · intro r hr; exact (reflAlias_mem k r).mpr hr
    · intro a ha b hb hab
      simpa only [reflAlias_involution] using congrArg reflAlias hab
    · intro r hr
      exact ⟨reflAlias r,(reflAlias_mem k r).mpr hr,reflAlias_involution r⟩
    · intro r hr; rfl
  rw [he]
  simp_rw [graphTerm_reflect]
  by_cases h:i=2 <;> simp [reflMom,h,Finset.sum_neg_distrib]

end
end XuGap.NativeReflectedBandVector947
#print axioms XuGap.NativeReflectedBandVector947.reflMom_involution
#print axioms XuGap.NativeReflectedBandVector947.reflAlias_involution
#print axioms XuGap.NativeReflectedBandVector947.reflAlias_mem
#print axioms XuGap.NativeReflectedBandVector947.aliasArg_reflect
#print axioms XuGap.NativeReflectedBandVector947.box_even
#print axioms XuGap.NativeReflectedBandVector947.boxProduct_reflect
#print axioms XuGap.NativeReflectedBandVector947.wilson_reflect
#print axioms XuGap.NativeReflectedBandVector947.graphTerm_reflect
#print axioms XuGap.NativeReflectedBandVector947.smoothBandWidth_reflect
