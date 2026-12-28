import XuGap.ActualNativeComplexHolomorphic
import XuGap.ActualNativeComplexOperator
namespace XuGap.ActualNativeFilledHolomorphic
noncomputable section
open Complex
open scoped BigOperators
open XuGap.ActualNativeComplexAlias XuGap.ActualNativeComplexAliasSum
open XuGap.ActualNativeComplexCone XuGap.ActualNativeComplexWilson
open XuGap.ActualNativeComplexFilled XuGap.ActualNativeComplexHolomorphic
open XuGap.ActualNativeComplexOperator XuGap.ActualNativePrincipalFill
open XuGap.NativeActualSmoothBand947 XuGap.NativeSmoothBandRealDenom947
open XuGap.MagneticSpin947

theorem pDen_slice_diff (k:ℕ) (p:Fin 4→ℂ) (j:Fin 4) (z:ℂ)
    (hq:∀ i,|(q0 k (Function.update p j z) i).im|≤uniformWidth):
    DifferentiableAt ℂ (fun w=>pDen k (Function.update p j w)) z:=by
  let f(w:ℂ):ℂ:=(w+2*(Real.pi:ℂ)*((0:Alias) j:ℂ))/((2*k+1:ℕ):ℂ)
  have hf:Differentiable ℂ f:=(differentiable_id.add (differentiable_const _)).div_const _
  have h1:=denom_slice (q0 k p) j (f z) (by intro i; unfold q0; rw [←aliasArg_update]; exact hq i)
  have hh:=h1.comp z (hf z)
  unfold pDen q0
  apply DifferentiableAt.const_mul
  simpa only [Function.comp_def,←aliasArg_update,f,q0] using hh

theorem pAmp_slice_diff (k:ℕ) (p:Fin 4→ℂ) (j:Fin 4):
    Differentiable ℂ (fun w=>pAmp k (Function.update p j w)):=by
  let f(w:ℂ):ℂ:=(w+2*(Real.pi:ℂ)*((0:Alias) j:ℂ))/((2*k+1:ℕ):ℂ)
  have hf:Differentiable ℂ f:=(differentiable_id.add (differentiable_const _)).div_const _
  have h:=((complexBox_slice_diff k (q0 k p) j).comp hf).pow 8
  simpa only [Function.comp_def,pAmp,q0,←aliasArg_update,f] using h

theorem pSine_slice_diff (k:ℕ) (p:Fin 4→ℂ) (j i:Fin 4):
    Differentiable ℂ (fun w=>pSine k (Function.update p j w) i):=by
  unfold pSine q0
  have h:Differentiable ℂ (fun w:ℂ=>complexAliasArg (2*k+1) (Function.update p j w) 0 i):=by
    unfold complexAliasArg
    exact ((component_update_diff p j i).add (differentiable_const _)).div_const _
  exact (Complex.differentiable_sin.comp h).const_mul _

theorem pOther_slice_diff (k:ℕ) (p:Fin 4→ℂ) (j:Fin 4) (z:ℂ)
    (hq:∀ i,|(q0 k (Function.update p j z) i).im|≤uniformWidth):
    DifferentiableAt ℂ (fun w=>pOther k (Function.update p j w)) z:=by
  let f(w:ℂ):ℂ:=(w+2*(Real.pi:ℂ)*((0:Alias) j:ℂ))/((2*k+1:ℕ):ℂ)
  have hf:Differentiable ℂ f:=(differentiable_id.add (differentiable_const _)).div_const _
  have h1:=complexOmega_slice_differentiable (q0 k p) j (f z) (by intro i; unfold q0; rw [←aliasArg_update]; exact hq i)
  have hW:Differentiable ℂ (fun w:ℂ=>complexW (Function.update (q0 k p) j w)):=by
    unfold complexW
    have hh (i:Fin 4):Differentiable ℂ (fun w:ℂ=>1-Complex.cos (Function.update (q0 k p) j w i)):=
      (differentiable_const _).sub (Complex.differentiable_cos.comp (component_update_diff (q0 k p) j i))
    exact (Differentiable.sum (fun i (_:i∈Finset.univ)=>hh i)).sub (differentiable_const _)
  have hh:=(h1.sub (hW (f z))).comp z (hf z)
  simpa only [Function.comp_def,pOther,q0,←aliasArg_update,f] using hh

theorem regScalar_slice_diff (k:ℕ) (p:Fin 4→ℂ) (j:Fin 4) (z:ℂ)
    (hq:∀ r∈centeredAliases k,∀ l,|(complexAliasArg (2*k+1) (Function.update p j z) r l).im|≤uniformWidth)
    (hd:∀ r∈(centeredAliases k).erase 0,denom (complexAliasArg (2*k+1) (Function.update p j z) r)≠0):
    DifferentiableAt ℂ (fun w=>regScalar k (Function.update p j w)) z:=by
  have h0:=hq 0 (centeredAliases_zero k)
  have hD:=pDen_slice_diff k p j z h0
  have hA:=pAmp_slice_diff k p j z
  have hB:=pOther_slice_diff k p j z h0
  have hu(i:Fin 4):DifferentiableAt ℂ (fun w=>npVector k (Function.update p j w) i) z:=
    npVector_slice_diff k p j i z (fun r hr=>hq r (Finset.mem_of_mem_erase hr)) hd
  have hs(i:Fin 4):DifferentiableAt ℂ (fun w=>pSine k (Function.update p j w) i) z:=
    pSine_slice_diff k p j i z
  have h1:DifferentiableAt ℂ (fun w=>∑ i:Fin 4,npVector k (Function.update p j w) i*npVector k (Function.update p j w) i) z:=
    DifferentiableAt.sum (fun i _=>(hu i).mul (hu i))
  have h2:DifferentiableAt ℂ (fun w=>∑ i:Fin 4,pSine k (Function.update p j w) i*npVector k (Function.update p j w) i) z:=
    DifferentiableAt.sum (fun i _=>(hs i).mul (hu i))
  unfold regScalar
  exact ((hD.mul ((differentiableAt_const _).add h1)).add (((differentiableAt_const _).mul hA).mul h2)).add ((hA.pow 2).mul hB)

theorem regVector_slice_diff (k:ℕ) (p:Fin 4→ℂ) (j i:Fin 4) (z:ℂ)
    (hq:∀ r∈centeredAliases k,∀ l,|(complexAliasArg (2*k+1) (Function.update p j z) r l).im|≤uniformWidth)
    (hd:∀ r∈(centeredAliases k).erase 0,denom (complexAliasArg (2*k+1) (Function.update p j z) r)≠0):
    DifferentiableAt ℂ (fun w=>regVector k (Function.update p j w) i) z:=by
  have hA:=pAmp_slice_diff k p j z
  have hs:=pSine_slice_diff k p j i z
  have hD:=pDen_slice_diff k p j z (hq 0 (centeredAliases_zero k))
  have hu:=npVector_slice_diff k p j i z (fun r hr=>hq r (Finset.mem_of_mem_erase hr)) hd
  unfold regVector
  exact (hA.mul hs).add (hD.mul hu)

theorem filledApply_slice_diff (k:ℕ) (p:Fin 4→ℂ) (j:Fin 4) (z:ℂ) (v:Spin)
    (hq:∀ r∈centeredAliases k,∀ l,|(complexAliasArg (2*k+1) (Function.update p j z) r l).im|≤uniformWidth)
    (hd:∀ r∈(centeredAliases k).erase 0,denom (complexAliasArg (2*k+1) (Function.update p j z) r)≠0)
    (hH:regScalar k (Function.update p j z)≠0):
    DifferentiableAt ℂ (fun w=>filledApply k (Function.update p j w) v) z:=by
  have hsc:=regScalar_slice_diff k p j z hq hd
  have hD:=pDen_slice_diff k p j z (hq 0 (centeredAliases_zero k))
  have hvec(i:Fin 4):DifferentiableAt ℂ (fun w=>regVector k (Function.update p j w) i) z:=
    regVector_slice_diff k p j i z hq hd
  have hs:DifferentiableAt ℂ (fun w=>complexSlash (regVector k (Function.update p j w)) v) z:=by
    unfold complexSlash
    exact DifferentiableAt.sum (fun i _=>(hvec i).smul (differentiableAt_const _))
  unfold filledApply
  exact (hsc.inv hH).smul ((hD.smul (differentiableAt_const _)).add ((differentiableAt_const _).smul hs))

#print axioms XuGap.ActualNativeFilledHolomorphic.pDen_slice_diff
#print axioms XuGap.ActualNativeFilledHolomorphic.pAmp_slice_diff
#print axioms XuGap.ActualNativeFilledHolomorphic.pSine_slice_diff
#print axioms XuGap.ActualNativeFilledHolomorphic.pOther_slice_diff
#print axioms XuGap.ActualNativeFilledHolomorphic.regScalar_slice_diff
#print axioms XuGap.ActualNativeFilledHolomorphic.regVector_slice_diff
#print axioms XuGap.ActualNativeFilledHolomorphic.filledApply_slice_diff
end
end XuGap.ActualNativeFilledHolomorphic
