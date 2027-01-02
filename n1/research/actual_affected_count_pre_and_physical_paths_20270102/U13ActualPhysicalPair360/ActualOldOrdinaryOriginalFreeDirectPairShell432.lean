import ActualOldOrdinaryOriginalFreeDirectPair432
/-! Actual finite stored old direct AP/color same-residue pair shell.
All periods after J,K,η and actual b=0 or scalar-only b=1. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
set_option maxHeartbeats 1500000
theorem actualOldOrdinaryOriginalFreeDirectPairShell432(J:ℕ):
    ∃η:ℝ,0<η ∧ ∃K:Bool→ℝ,(∀b,0≤K b) ∧
      ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀q∈s::tail,q.L%2=1)→
      ∀(N M:ℕ)[NeZero N],N=s.L*M→
      ∀(A B:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
      (xbase:ActualOldOrdinaryFineCell432 s.L→LiftVector)
      (y₁ y₂:LiftVector→ActualOldOrdinaryFineCell432 s.L→(Fin 4→ZMod M))
      (j₁ j₂:Fin 4)(p₁ p₂ b₁ b₂:Bool)(μ₁ μ₂:Fin 4)(a:ℝ)(u:LiftVector)(c₁ e₁ c₂ e₂:Fin 3),
      0≤a→a*(s.L:ℝ)≤η/4→
      let U:ℝ:=(actualOrdinaryEllCoverLength432 u:ℝ)/(s.L:ℝ)
      let C:=16*K b₁*K b₂*(s.L:ℝ)/(s.L:ℝ)^
        (actualOldOrdinaryEndOrder432 b₁+actualOldOrdinaryEndOrder432 b₂)
      let W:=fun d=>actualOldOrdinaryOriginalFreeDirectPairWeighted432 N M s tail A B cut xbase y₁ y₂
        j₁ j₂ p₁ p₂ b₁ b₂ μ₁ μ₂ a u d c₁ e₁ c₂ e₂
      Summable W ∧ (∑'d:LiftVector,W d)≤
        Real.exp ((η/4)*(U+8))*(25*C*(1+U)^2*Real.exp (4*(η/2)+(η/2)*U)*
          ∑'z:LiftVector,(1+(actualOrdinaryEllCoverLength432 z:ℝ))^2*
            Real.exp (-(η-η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))):=by
  obtain ⟨η,hη,K,hK,hS⟩:=actualOldOrdinaryOriginalFreePairPhysicalShell432 J
  refine ⟨η,hη,K,hK,?_⟩
  intro s tail hJ hAd hm hodd N M _ hNM A B cut xbase y₁ y₂ j₁ j₂ p₁ p₂ b₁ b₂ μ₁ μ₂ a u c₁ e₁ c₂ e₂ ha haw
  let V:=actualOldOrdinaryOriginalFreePairPhysicalWeighted432 s tail j₁ j₂ p₁ p₂ b₁ b₂ μ₁ μ₂ a u
  let W:=fun d=>actualOldOrdinaryOriginalFreeDirectPairWeighted432 N M s tail A B cut xbase y₁ y₂
        j₁ j₂ p₁ p₂ b₁ b₂ μ₁ μ₂ a u d c₁ e₁ c₂ e₂
  have hV:=hS s tail hJ hAd hm hodd j₁ j₂ p₁ p₂ b₁ b₂ μ₁ μ₂ a u ha haw
  have hD(d:LiftVector):0≤W d ∧ W d≤V d:=
    actualOldOrdinaryOriginalFreeDirectPairDom432 N M s hNM tail A B cut xbase y₁ y₂ j₁ j₂ p₁ p₂ b₁ b₂ μ₁ μ₂ a u d c₁ e₁ c₂ e₂
  have hW:Summable W:=Summable.of_nonneg_of_le (fun d=>(hD d).1) (fun d=>(hD d).2) hV.1
  exact ⟨hW,(hW.tsum_le_tsum (fun d=>(hD d).2) hV.1).trans hV.2⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFreeDirectPairShell432
