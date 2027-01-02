import Step05ActualNativeOriginalProjectionCoverOrigin432

/-! Actual infinite lifted-cover action of the regular old projection
on a constant local spin test. This extracts the local profile H(0),
never a finite antiperiodic constant mode. Particle complement uses
one literal identity coefficient at the zero displacement. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Matrix Complex
open scoped BigOperators

def rawTopNativeOriginalComplementCoverCoeff432(steps:List ActualOrdinaryHistoryStep)(i j:Fin 4)(z:LiftVector):ℂ:=
  (if z=0 then (1:Matrix (Fin 4) (Fin 4) ℂ) i j else 0)-rawTopNativeOriginalProjectionCoverCoeff432 steps i j z

theorem rawTopNativeOriginalProjectionConstantAction432(J:ℕ):
    ∃η B:ℝ,0<η∧0<B∧∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      1<actualOldOrdinarySpinWidthLiteral432 (s::tail)→∀i:Fin 4,∀v:Fin 4→ℂ,
      HasSum (fun z:LiftVector=>∑j:Fin 4,rawTopNativeOriginalProjectionCoverCoeff432 (s::tail) i j z*v j)
        ((((1/2:ℂ) • ((1:Matrix (Fin 4) (Fin 4) ℂ)-actualOldOrdinaryPaperGammaFive432)).mulVec v) i) ∧
      HasSum (fun z:LiftVector=>∑j:Fin 4,rawTopNativeOriginalComplementCoverCoeff432 (s::tail) i j z*v j)
        ((((1:Matrix (Fin 4) (Fin 4) ℂ)-(1/2:ℂ) • ((1:Matrix (Fin 4) (Fin 4) ℂ)-actualOldOrdinaryPaperGammaFive432)).mulVec v) i):=by
  obtain ⟨η,B,hη,hB,h⟩:=rawTopNativeOriginalProjectionCoverOrigin432 J
  refine ⟨η,B,hη,hB,?_⟩
  intro s tail hJ hAd hm hodd hM i v
  let P:Matrix (Fin 4) (Fin 4) ℂ:=(1/2:ℂ) • ((1:Matrix (Fin 4) (Fin 4) ℂ)-actualOldOrdinaryPaperGammaFive432)
  have hP(j:Fin 4):HasSum (fun z:LiftVector=>rawTopNativeOriginalProjectionCoverCoeff432 (s::tail) i j z) (P i j):=
    (h s tail hJ hAd hm hodd hM i j).2
  have hC(j:Fin 4):HasSum (fun z:LiftVector=>rawTopNativeOriginalComplementCoverCoeff432 (s::tail) i j z)
      ((1-P) i j):=by
    classical
    have hId:HasSum (fun z:LiftVector=>if z=0 then (1:Matrix (Fin 4) (Fin 4) ℂ) i j else 0) ((1:Matrix (Fin 4) (Fin 4) ℂ) i j):=
      hasSum_ite_eq _ _
    exact hId.sub (hP j)
  have sumRows(F:Fin 4→LiftVector→ℂ)(a:Fin 4→ℂ)(hF:∀j,HasSum (F j) (a j)):
      ∀S:Finset (Fin 4),HasSum (fun z=>∑j∈S,F j z*v j) (∑j∈S,a j*v j):=by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty=>simpa using (hasSum_zero:HasSum (fun _:LiftVector=>(0:ℂ)) 0)
    | insert j S hj ih=>
      simp only [Finset.sum_insert hj]
      exact ((hF j).mul_right (v j)).add ih
  constructor
  · change HasSum _ (∑j:Fin 4,P i j*v j)
    exact sumRows (fun j z=>rawTopNativeOriginalProjectionCoverCoeff432 (s::tail) i j z) (P i) hP Finset.univ
  · change HasSum _ (∑j:Fin 4,(1-P) i j*v j)
    exact sumRows (fun j z=>rawTopNativeOriginalComplementCoverCoeff432 (s::tail) i j z) ((1-P) i) hC Finset.univ

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeOriginalProjectionConstantAction432
