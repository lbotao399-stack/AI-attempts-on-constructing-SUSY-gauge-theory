import Step05ActualNativeOriginalProjectionCover432

/-! Exact physical original regular projected cover with a positive
weighted absolute mass before period, obtained from actual face
contour decay. Useful for genuine inherited spin end transport;
no assumed weighted projection row or finite AP constant. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators

theorem rawTopNativeOriginalProjectionWeightedCover432(J:ℕ):
    ∃η B:ℝ,0<η∧0≤B∧∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      1<actualOldOrdinarySpinWidthLiteral432 (s::tail)→∀i j:Fin 4,
      Summable (fun z:LiftVector=>Real.exp (η*(actualOrdinaryEllCoverLength432 z:ℝ))*
        ‖rawTopNativeOriginalProjectionCoverCoeff432 (s::tail) i j z‖)∧
      (∑'z:LiftVector,Real.exp (η*(actualOrdinaryEllCoverLength432 z:ℝ))*
        ‖rawTopNativeOriginalProjectionCoverCoeff432 (s::tail) i j z‖)≤B:=by
  obtain ⟨w,C,hw,hC,h⟩:=rawTopNativeOriginalProjectionCover432 J
  let η:=w/2
  let g:=fun z:LiftVector=>C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))
  have hη:0<η:=by unfold η;positivity
  have hS:Summable g:=by
    have hs:=actualOrdinaryEllCoverGeomSummable432 (Real.exp (-η))
      (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hη))
    have he:(fun z:LiftVector=>Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))=
        (fun z:LiftVector=>(Real.exp (-η))^(actualOrdinaryEllCoverLength432 z)):=by
      funext z;rw [←Real.exp_nat_mul];congr 1;ring
    have hs':Summable (fun z:LiftVector=>Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))) := by rw [he];exact hs
    exact hs'.mul_left C
  have hg(z:LiftVector):0≤g z:=by unfold g;positivity
  refine ⟨η,∑'z,g z,hη,tsum_nonneg hg,?_⟩
  intro s tail hJ hAd hm hodd hM i j
  let F:=fun z:LiftVector=>Real.exp (η*(actualOrdinaryEllCoverLength432 z:ℝ))*
      ‖rawTopNativeOriginalProjectionCoverCoeff432 (s::tail) i j z‖
  have hPrice:= (h s tail hJ hAd hm hodd hM i j).1
  have hF(z:LiftVector):0≤F z:=by unfold F;positivity
  have hDom(z:LiftVector):F z≤g z:=by
    unfold F g
    calc
      _≤Real.exp (η*(actualOrdinaryEllCoverLength432 z:ℝ))*(C*Real.exp (-w*(actualOrdinaryEllCoverLength432 z:ℝ))):=
        mul_le_mul_of_nonneg_left (hPrice z) (Real.exp_pos _).le
      _=C*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
        rw [←mul_assoc,mul_comm (Real.exp _) C,mul_assoc,←Real.exp_add]
        congr 2
        unfold η
        ring
  have hsF:Summable F:=Summable.of_nonneg_of_le hF hDom hS
  exact ⟨hsF,hsF.tsum_le_tsum hDom hS⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeOriginalProjectionWeightedCover432
