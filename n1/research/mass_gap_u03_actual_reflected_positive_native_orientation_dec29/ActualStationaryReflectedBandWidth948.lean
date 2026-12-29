import XuGap.NativeBandNegation947

/-! Exact *third coordinate only* reflection of actual original
smooth four-box symbol at every odd width M=2k+1. This is the
reflection used by NativeSlots/neutralSite, not a fictitious
full inversion or a change of graph normalization. -/
noncomputable section
namespace XuGap.ActualStationaryReflectedBandWidth948
open scoped BigOperators
open Finset Real XuGap.NativeSmoothBandRealDenom947 XuGap.NativeSmoothBandAlias947
open XuGap.NativeSmoothBandAliasSum947 XuGap.NativeSmoothBandVector947
open XuGap.NativeActualSmoothBand947 XuGap.NativeOverlapGradientSymbol947
open XuGap.NativeBandNegation947

def turnP (p:Momentum):Momentum:=fun i=>if i=2 then -p i else p i
def turnA (r:Alias):Alias:=fun i=>if i=2 then -r i else r i

theorem turnP_twice (p:Momentum):turnP (turnP p)=p:=by
  funext i
  by_cases h:i=2 <;> simp [turnP,h]
theorem turnA_twice (r:Alias):turnA (turnA r)=r:=by
  funext i
  by_cases h:i=2 <;> simp [turnA,h]

theorem alias_mem_turn (k:ℕ) (r:Alias):turnA r∈centeredAliases k↔r∈centeredAliases k:=by
  simp only [centeredAliases,Fintype.mem_piFinset,Finset.mem_Icc,turnA]
  constructor <;> intro h i <;> specialize h i <;> by_cases hi:i=2 <;> simp [hi] at * <;> omega

theorem aliasArg_turn (M:ℕ) (p:Momentum) (r:Alias):
    aliasArg M (turnP p) (turnA r)=turnP (aliasArg M p r):=by
  funext i
  by_cases hi:i=2 <;> simp [aliasArg,turnP,turnA,hi,neg_div]; ring

theorem boxProduct_turn (M:ℕ) (q:Momentum):boxProduct M (turnP q)=boxProduct M q:=by
  unfold boxProduct
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi:i=2 <;> simp [turnP,hi,boxFactor_even]

theorem wilson_turn (q:Momentum):wilsonOmega (turnP q)=wilsonOmega q ∧ wilsonW (turnP q)=wilsonW q:=by
  have hw:wilsonW (turnP q)=wilsonW q:=by
    unfold wilsonW wilsonT
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi:i=2 <;> simp [wilsonZ,turnP,hi,Real.cos_neg]
  refine ⟨?_,hw⟩
  unfold wilsonOmega wilsonS2
  rw [hw]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi:i=2 <;> simp [turnP,hi,Real.sin_neg]

theorem graphTerm_turn (M:ℕ) (p:Momentum) (r:Alias) (i:Fin 4):
    graphTerm M (turnP p) (turnA r) i=if i=2 then -graphTerm M p r i else graphTerm M p r i:=by
  unfold graphTerm
  rw [aliasArg_turn,boxProduct_turn,(wilson_turn _).1,(wilson_turn _).2]
  by_cases hi:i=2 <;> simp [turnP,hi,Real.sin_neg,neg_div,mul_neg]

theorem actual_width_turn (k:ℕ) (p:Momentum):
    smoothBandWidth k (turnP p)=turnP (smoothBandWidth k p):=by
  classical
  funext i
  unfold smoothBandWidth smoothGraphVector turnP
  change (∑ r∈centeredAliases k,graphTerm (2*k+1) (turnP p) r i)=
    if i=2 then -(∑ r∈centeredAliases k,graphTerm (2*k+1) p r i) else ∑ r∈centeredAliases k,graphTerm (2*k+1) p r i
  have he:(∑ r∈centeredAliases k,graphTerm (2*k+1) (turnP p) r i)=
      ∑ r∈centeredAliases k,graphTerm (2*k+1) (turnP p) (turnA r) i:=by
    symm
    apply Finset.sum_bij (fun r _=>turnA r)
    · intro r hr;exact (alias_mem_turn k r).mpr hr
    · intro a _ b _ hab;exact Function.Involutive.injective turnA_twice hab
    · intro r hr;exact ⟨turnA r,(alias_mem_turn k r).mpr hr,turnA_twice r⟩
    · intro r _;rfl
  rw [he]
  by_cases hi:i=2 <;> simp [graphTerm_turn,hi,Finset.sum_neg_distrib]

end XuGap.ActualStationaryReflectedBandWidth948
end
#print axioms XuGap.ActualStationaryReflectedBandWidth948.alias_mem_turn
#print axioms XuGap.ActualStationaryReflectedBandWidth948.aliasArg_turn
#print axioms XuGap.ActualStationaryReflectedBandWidth948.boxProduct_turn
#print axioms XuGap.ActualStationaryReflectedBandWidth948.wilson_turn
#print axioms XuGap.ActualStationaryReflectedBandWidth948.graphTerm_turn
#print axioms XuGap.ActualStationaryReflectedBandWidth948.actual_width_turn
