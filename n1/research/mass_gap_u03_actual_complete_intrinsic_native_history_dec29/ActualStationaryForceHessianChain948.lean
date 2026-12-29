import XuGap.ActualStationaryForceSecondChain948

/-! Actual derivative of force derivative along same branch.
Polarize the actual Fréchet Hessian in fine/coarse blocks, preserving
both mixed orders and dividing by two only for Taylor normalization. -/
noncomputable section
namespace XuGap.ActualStationaryForceHessianChain948
open Filter Topology Set
open XuGap.ActualStationaryForceJets948 XuGap.ActualStationaryForceSecondChain948
variable {E B F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem hessian_diagonal (J:ForceJets (E:=E) (B:=B) (F:=F))
    (Hess:(B×E)→L[ℝ]((B×E)→L[ℝ]F)) (b:B) (v:E)
    (hff:Hess (0,v) (0,v)=(2:ℝ)•J.fineFine v v)
    (hfc:Hess (0,v) (b,0)+Hess (b,0) (0,v)=(2:ℝ)•J.fineCoarse v b)
    (hcc:Hess (b,0) (b,0)=(2:ℝ)•J.coarseCoarse b b):
    Hess (b,v) (b,v)=(2:ℝ)•quadratic J v b := by
  have e: (b,v)=(0,v)+(b,0):=by simp
  calc
    _=Hess ((0,v)+(b,0)) ((0,v)+(b,0)):=congrArg (fun p:B×E=>Hess p p) e
    _=Hess (0,v) (0,v)+(Hess (0,v) (b,0)+Hess (b,0) (0,v))+Hess (b,0) (b,0):=by
      simp only [map_add,ContinuousLinearMap.add_apply]; abel
    _=_:=by rw [hff,hfc,hcc]; simp [quadratic,smul_add]

theorem actual_hessian_along (A:(B×E)→((B×E)→L[ℝ]F))
    (Hess:(B×E)→L[ℝ]((B×E)→L[ℝ]F)) (b:B) (v:ℝ→E) (v1:E)
    (hA:HasFDerivAt A Hess ((0:ℝ)•b,v 0)) (hv:HasDerivAt v v1 0):
    HasDerivAt (fun t:ℝ=>A (t • b,v t)) (Hess (b,v1)) 0 := by
  have hb:HasDerivAt (fun t:ℝ=>t•b) b 0:=by simpa using (hasDerivAt_id (0:ℝ)).smul_const b
  have hp:HasDerivAt (fun t:ℝ=>(t•b,v t)) (b,v1) 0:=hb.prodMk hv
  exact hA.comp_hasDerivAt 0 hp

end XuGap.ActualStationaryForceHessianChain948
end

#print axioms XuGap.ActualStationaryForceHessianChain948.hessian_diagonal
#print axioms XuGap.ActualStationaryForceHessianChain948.actual_hessian_along
