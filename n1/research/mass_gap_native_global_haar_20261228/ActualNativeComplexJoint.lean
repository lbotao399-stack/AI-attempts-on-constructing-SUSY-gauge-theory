import XuGap.ActualNativeComplexHolomorphic
import XuGap.ActualNativeComplexOperator
namespace XuGap.ActualNativeComplexJoint
noncomputable section
open Complex
open scoped BigOperators
open XuGap.ActualNativeComplexAlias XuGap.ActualNativeComplexAliasSum
open XuGap.ActualNativeComplexCone XuGap.ActualNativeComplexWilson
open XuGap.ActualNativeComplexFilled XuGap.ActualNativeComplexOperator
open XuGap.ActualNativePuncturedPeriodic XuGap.MagneticSpin947
open XuGap.NativeActualSmoothBand947 XuGap.NativeSmoothBandRealDenom947

theorem aliasArg_joint_diff (M:ℕ) (r:Alias):
    Differentiable ℂ (fun p:Fin 4→ℂ=>complexAliasArg M p r):=by
  apply differentiable_pi.mpr
  intro i
  unfold complexAliasArg
  have h1:Differentiable ℂ (fun p:Fin 4→ℂ=>p i+2*(Real.pi:ℂ)*(r i:ℂ)):=
    (ContinuousLinearMap.proj i : (Fin 4→ℂ)→L[ℂ]ℂ).differentiable.add (differentiable_const _)
  simpa only [div_eq_mul_inv] using h1.mul_const ((M:ℂ)⁻¹)

theorem box_joint_diff (k:ℕ):Differentiable ℂ (complexBox k):=by
  unfold complexBox
  have h(i:Fin 4):Differentiable ℂ (fun q:Fin 4→ℂ=>complexDirichletBox k (q i)):=
    (complexDirichletBox_differentiable k).comp (ContinuousLinearMap.proj i : (Fin 4→ℂ)→L[ℂ]ℂ).differentiable
  have hh(s:Finset (Fin 4)):Differentiable ℂ (fun q:Fin 4→ℂ=>∏ i∈s,complexDirichletBox k (q i)):=by
    induction s using Finset.induction_on with
    | empty=>simp
    | @insert i s hi ih=>simpa [Finset.prod_insert hi] using (h i).mul ih
  exact hh Finset.univ

theorem W_joint_diff:Differentiable ℂ complexW:=by
  unfold complexW
  have h (i:Fin 4):Differentiable ℂ (fun q:Fin 4→ℂ=>(1:ℂ)-Complex.cos (q i)):=
    (differentiable_const _).sub
      (Complex.differentiable_cos.comp (ContinuousLinearMap.proj i : (Fin 4→ℂ)→L[ℂ]ℂ).differentiable)
  have hs:Differentiable ℂ (fun q:Fin 4→ℂ=>∑ i:Fin 4, ((1:ℂ)-Complex.cos (q i))):=
    Differentiable.sum (fun i _=>h i)
  exact hs.sub (differentiable_const _)

theorem Q_joint_diff:Differentiable ℂ complexQ:=by
  unfold complexQ
  exact (W_joint_diff.pow 2).add (Differentiable.sum (fun (i:Fin 4) _=>
    (Complex.differentiable_sin.comp (ContinuousLinearMap.proj i : (Fin 4→ℂ)→L[ℂ]ℂ).differentiable).pow 2))

theorem Omega_joint_diff (q:Fin 4→ℂ) (hq:∀ j,|(q j).im|≤uniformWidth):
    DifferentiableAt ℂ complexOmega q:=by
  have h:complexQ q∈Complex.slitPlane:=Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le (by norm_num) (complexQ_re_floor q hq)))
  unfold complexOmega
  have hh:DifferentiableAt ℂ (fun w:Fin 4→ℂ=>Complex.log (complexQ w)) q:=
    (Complex.differentiableAt_log h).comp q Q_joint_diff.differentiableAt
  have hhalf:DifferentiableAt ℂ (fun w:Fin 4→ℂ=>Complex.log (complexQ w)/2) q:=by simpa only [div_eq_mul_inv] using hh.mul_const ((2:ℂ)⁻¹)
  exact Complex.differentiable_exp.differentiableAt.comp q hhalf

theorem denom_joint_diff (q:Fin 4→ℂ) (hq:∀ j,|(q j).im|≤uniformWidth):
    DifferentiableAt ℂ denom q:=(Omega_joint_diff q hq).add W_joint_diff.differentiableAt

theorem rawTerm_joint_diff (k:ℕ) (q:Fin 4→ℂ) (i:Fin 4)
    (hq:∀ j,|(q j).im|≤uniformWidth) (hd:denom q≠0):
    DifferentiableAt ℂ (fun w=>rawTerm k w i) q:=by
  unfold rawTerm
  have hsin:Differentiable ℂ (fun w:Fin 4→ℂ=>Complex.sin (w i)):=
    Complex.differentiable_sin.comp (ContinuousLinearMap.proj i : (Fin 4→ℂ)→L[ℂ]ℂ).differentiable
  have h1:DifferentiableAt ℂ (fun w:Fin 4→ℂ=>((2*k+1:ℕ):ℂ)⁻¹*Complex.sin (w i)) q:=
    (hsin.const_mul _).differentiableAt
  have h2:DifferentiableAt ℂ (fun w:Fin 4→ℂ=>complexBox k w^8) q:=((box_joint_diff k).pow 8).differentiableAt
  have hdiv:DifferentiableAt ℂ (fun w:Fin 4→ℂ=>(((2*k+1:ℕ):ℂ)⁻¹*Complex.sin (w i))/denom w) q:=
    by simpa only [div_eq_mul_inv] using h1.mul ((denom_joint_diff q hq).inv hd)
  exact h2.mul hdiv

theorem fullGraph_joint_diff (k:ℕ) (p:Fin 4→ℂ) (i:Fin 4)
    (hq:∀ r∈centeredAliases k,∀ l,|(complexAliasArg (2*k+1) p r l).im|≤uniformWidth)
    (hd:∀ r∈centeredAliases k,denom (complexAliasArg (2*k+1) p r)≠0):
    DifferentiableAt ℂ (fun w=>fullGraph k w i) p:=by
  unfold fullGraph
  apply DifferentiableAt.sum
  intro r hr
  have h : DifferentiableAt ℂ (fun w=>rawTerm k w i) (complexAliasArg (2*k+1) p r):=
    rawTerm_joint_diff k _ i (hq r hr) (hd r hr)
  exact h.comp p (aliasArg_joint_diff (2*k+1) r).differentiableAt

theorem npVector_joint_diff (k:ℕ) (p:Fin 4→ℂ) (i:Fin 4)
    (hq:∀ r∈(centeredAliases k).erase 0,∀ l,|(complexAliasArg (2*k+1) p r l).im|≤uniformWidth)
    (hd:∀ r∈(centeredAliases k).erase 0,denom (complexAliasArg (2*k+1) p r)≠0):
    DifferentiableAt ℂ (fun w=>npVector k w i) p:=by
  unfold npVector
  apply DifferentiableAt.sum
  intro r hr
  have h : DifferentiableAt ℂ (fun w=>rawTerm k w i) (complexAliasArg (2*k+1) p r):=
    rawTerm_joint_diff k _ i (hq r hr) (hd r hr)
  exact h.comp p (aliasArg_joint_diff (2*k+1) r).differentiableAt

theorem filledApply_joint_diff (k:ℕ) (p:Fin 4→ℂ) (v:Spin)
    (hq:∀ r∈centeredAliases k,∀ l,|(complexAliasArg (2*k+1) p r l).im|≤uniformWidth)
    (hd:∀ r∈(centeredAliases k).erase 0,denom (complexAliasArg (2*k+1) p r)≠0)
    (hH:regScalar k p≠0):
    DifferentiableAt ℂ (fun w=>filledApply k w v) p:=by
  have hq0:=hq 0 (centeredAliases_zero k)
  have ha:=aliasArg_joint_diff (2*k+1) 0
  have hD:DifferentiableAt ℂ (pDen k) p:=by
    unfold pDen q0
    exact ((denom_joint_diff _ hq0).comp p ha.differentiableAt).const_mul _
  have hA:DifferentiableAt ℂ (pAmp k) p:=by
    unfold pAmp q0
    exact (((box_joint_diff k).comp ha).pow 8).differentiableAt
  have hB:DifferentiableAt ℂ (pOther k) p:=by
    unfold pOther q0
    exact (((Omega_joint_diff _ hq0).sub W_joint_diff.differentiableAt).comp p ha.differentiableAt)
  have hs(i:Fin 4):DifferentiableAt ℂ (fun w=>pSine k w i) p:=by
    unfold pSine q0
    exact (((Complex.differentiable_sin.comp (ContinuousLinearMap.proj i : (Fin 4→ℂ)→L[ℂ]ℂ).differentiable).comp ha).const_mul _).differentiableAt
  have hu(i:Fin 4):DifferentiableAt ℂ (fun w=>npVector k w i) p:=
    npVector_joint_diff k p i (fun r hr=>hq r (Finset.mem_of_mem_erase hr)) hd
  have h1:DifferentiableAt ℂ (fun w=>∑ i:Fin 4,npVector k w i*npVector k w i) p:=
    DifferentiableAt.sum (fun i _=>(hu i).mul (hu i))
  have h2:DifferentiableAt ℂ (fun w=>∑ i:Fin 4,pSine k w i*npVector k w i) p:=
    DifferentiableAt.sum (fun i _=>(hs i).mul (hu i))
  have hHdiff:DifferentiableAt ℂ (regScalar k) p:=by
    unfold regScalar
    exact ((hD.mul ((differentiableAt_const _).add h1)).add (((differentiableAt_const _).mul hA).mul h2)).add ((hA.pow 2).mul hB)
  have hvec(i:Fin 4):DifferentiableAt ℂ (fun w=>regVector k w i) p:=by
    unfold regVector
    exact (hA.mul (hs i)).add (hD.mul (hu i))
  have hslash:DifferentiableAt ℂ (fun w=>complexSlash (regVector k w) v) p:=by
    unfold complexSlash
    exact DifferentiableAt.sum (fun i _=>(hvec i).smul (differentiableAt_const _))
  unfold filledApply
  exact (hHdiff.inv hH).smul ((hD.smul (differentiableAt_const _)).add ((differentiableAt_const _).smul hslash))

#print axioms XuGap.ActualNativeComplexJoint.aliasArg_joint_diff
#print axioms XuGap.ActualNativeComplexJoint.box_joint_diff
#print axioms XuGap.ActualNativeComplexJoint.W_joint_diff
#print axioms XuGap.ActualNativeComplexJoint.Q_joint_diff
#print axioms XuGap.ActualNativeComplexJoint.Omega_joint_diff
#print axioms XuGap.ActualNativeComplexJoint.denom_joint_diff
#print axioms XuGap.ActualNativeComplexJoint.rawTerm_joint_diff
#print axioms XuGap.ActualNativeComplexJoint.fullGraph_joint_diff
#print axioms XuGap.ActualNativeComplexJoint.npVector_joint_diff
#print axioms XuGap.ActualNativeComplexJoint.filledApply_joint_diff
end
end XuGap.ActualNativeComplexJoint
