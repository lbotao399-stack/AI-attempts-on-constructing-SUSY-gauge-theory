import XuGap.ActualNativePuncturedPeriodic
import XuGap.ActualNativeComplexFilled
namespace XuGap.ActualNativeComplexHolomorphic
noncomputable section
open Complex
open scoped BigOperators
open XuGap.ActualNativeComplexAlias XuGap.ActualNativeComplexAliasSum
open XuGap.ActualNativeComplexCone XuGap.ActualNativeComplexWilson
open XuGap.ActualNativeComplexFilled XuGap.ActualNativePuncturedPeriodic
open XuGap.NativeSmoothBandRealDenom947 XuGap.NativeActualSmoothBand947

theorem aliasArg_update (M:ℕ) (p:Fin 4→ℂ) (r:Alias) (j:Fin 4) (z:ℂ):
    complexAliasArg M (Function.update p j z) r =
      Function.update (complexAliasArg M p r) j ((z+2*(Real.pi:ℂ)*(r j:ℂ))/(M:ℂ)):=by
  funext i
  by_cases h:i=j
  · subst i; simp [complexAliasArg]
  · simp [complexAliasArg,Function.update_of_ne h]

theorem component_update_diff (p:Fin 4→ℂ) (j i:Fin 4):
    Differentiable ℂ (fun z:ℂ=>Function.update p j z i):=by
  by_cases h:i=j
  · subst i; simp
  · simpa only [Function.update_of_ne h] using (differentiable_const (p i))

theorem complexBox_slice_diff (k:ℕ) (p:Fin 4→ℂ) (j:Fin 4):
    Differentiable ℂ (fun z=>complexBox k (Function.update p j z)):=by
  unfold complexBox
  have h (i:Fin 4):Differentiable ℂ (fun z:ℂ=>complexDirichletBox k (Function.update p j z i)):=
    (complexDirichletBox_differentiable k).comp (component_update_diff p j i)
  have hprod (s:Finset (Fin 4)):Differentiable ℂ (fun z:ℂ=>∏ i∈s,complexDirichletBox k (Function.update p j z i)):=by
    induction s using Finset.induction_on with
    | empty=>simp
    | @insert i s hi ih=>simpa [Finset.prod_insert hi] using (h i).mul ih
  exact hprod Finset.univ

theorem rawTerm_slice_diff (k:ℕ) (q:Fin 4→ℂ) (j i:Fin 4) (z:ℂ)
    (hq:∀ l,|((Function.update q j z) l).im|≤uniformWidth)
    (hd:denom (Function.update q j z)≠0):
    DifferentiableAt ℂ (fun v=>rawTerm k (Function.update q j v) i) z:=by
  unfold rawTerm
  have hb : DifferentiableAt ℂ (fun v=>complexBox k (Function.update q j v)^8) z:=((complexBox_slice_diff k q j).pow 8).differentiableAt
  have hs: Differentiable ℂ (fun v:ℂ=>Complex.sin (Function.update q j v i)):=
    Complex.differentiable_sin.comp (component_update_diff q j i)
  exact hb.mul ((((differentiable_const _).mul hs).differentiableAt).div (denom_slice q j z hq) hd)

theorem rawAlias_slice_diff (k:ℕ) (p:Fin 4→ℂ) (r:Alias) (j i:Fin 4) (z:ℂ)
    (hq:∀ l,|(complexAliasArg (2*k+1) (Function.update p j z) r l).im|≤uniformWidth)
    (hd:denom (complexAliasArg (2*k+1) (Function.update p j z) r)≠0):
    DifferentiableAt ℂ (fun v=>rawTerm k (complexAliasArg (2*k+1) (Function.update p j v) r) i) z:=by
  let f(v:ℂ):ℂ:=(v+2*(Real.pi:ℂ)*(r j:ℂ))/((2*k+1:ℕ):ℂ)
  have hfd:Differentiable ℂ f:= (differentiable_id.add (differentiable_const _)).div_const _
  have h1:=rawTerm_slice_diff k (complexAliasArg (2*k+1) p r) j i (f z) (by
    intro l
    rw [←aliasArg_update]
    exact hq l) (by rw [←aliasArg_update];exact hd)
  have hh:=h1.comp z (hfd z)
  simpa only [Function.comp_def,←aliasArg_update,f] using hh

theorem fullGraph_slice_diff (k:ℕ) (p:Fin 4→ℂ) (j i:Fin 4) (z:ℂ)
    (hq:∀ r∈centeredAliases k,∀ l,|(complexAliasArg (2*k+1) (Function.update p j z) r l).im|≤uniformWidth)
    (hd:∀ r∈centeredAliases k,denom (complexAliasArg (2*k+1) (Function.update p j z) r)≠0):
    DifferentiableAt ℂ (fun v=>fullGraph k (Function.update p j v) i) z:=by
  unfold fullGraph
  exact DifferentiableAt.sum (fun r hr=>rawAlias_slice_diff k p r j i z (hq r hr) (hd r hr))

theorem npVector_slice_diff (k:ℕ) (p:Fin 4→ℂ) (j i:Fin 4) (z:ℂ)
    (hq:∀ r∈(centeredAliases k).erase 0,∀ l,|(complexAliasArg (2*k+1) (Function.update p j z) r l).im|≤uniformWidth)
    (hd:∀ r∈(centeredAliases k).erase 0,denom (complexAliasArg (2*k+1) (Function.update p j z) r)≠0):
    DifferentiableAt ℂ (fun v=>npVector k (Function.update p j v) i) z:=by
  unfold npVector
  exact DifferentiableAt.sum (fun r hr=>rawAlias_slice_diff k p r j i z (hq r hr) (hd r hr))

#print axioms XuGap.ActualNativeComplexHolomorphic.aliasArg_update
#print axioms XuGap.ActualNativeComplexHolomorphic.component_update_diff
#print axioms XuGap.ActualNativeComplexHolomorphic.complexBox_slice_diff
#print axioms XuGap.ActualNativeComplexHolomorphic.rawTerm_slice_diff
#print axioms XuGap.ActualNativeComplexHolomorphic.rawAlias_slice_diff
#print axioms XuGap.ActualNativeComplexHolomorphic.fullGraph_slice_diff
#print axioms XuGap.ActualNativeComplexHolomorphic.npVector_slice_diff
end
end XuGap.ActualNativeComplexHolomorphic
