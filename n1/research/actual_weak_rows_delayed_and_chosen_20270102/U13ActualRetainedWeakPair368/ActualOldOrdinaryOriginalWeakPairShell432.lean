import ActualOldOrdinaryOriginalWeakPair432
/-! Actual old weak direct End pair shell. The retained E support
is explicit; all actual N,M,L after fixed J constants. Both
literal signed mismatches consume only the actual path moments
already in the positive paired free shell, with factors 2δR for
each switched end. No claim that uncut paths have local weakness. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
set_option maxHeartbeats 1500000

theorem actualOldOrdinaryOriginalWeakPairShell432(J:ℕ):
    ∃η:ℝ,0<η ∧ ∃K:Bool→ℝ,(∀b,0≤K b) ∧
      ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀q∈s::tail,q.L%2=1)→
      ∀(N M:ℕ)[NeZero N],N=s.L*M→
      ∀(A B:((Fin 4→ZMod N)×Fin 4)→SU2)(cut:Fin 4→ZMod N)
      (E:Finset ((Fin 4→ZMod N)×Fin 4))(δ:ℝ),0≤δ→
      (∀e∈E,actualOldNativeRelativeChord432 (A e) (B e)≤δ)→
      ∀(xbase:LiftVector)(j₁ j₂:Fin 4)(p₁ p₂ b₁ b₂ m₁ m₂:Bool)
      (μ₁ μ₂:Fin 4)(a:ℝ)(u:LiftVector)(c₁ e₁ c₂ e₂:Fin 3),
      0≤a→a*(s.L:ℝ)≤η/4→
      let U:ℝ:=(actualOrdinaryEllCoverLength432 u:ℝ)/(s.L:ℝ)
      let R:ℝ:=(s.L:ℝ)*(U+8)
      let M₁:=if m₁ then 2*δ*R else 1
      let M₂:=if m₂ then 2*δ*R else 1
      let C:=16*K b₁*K b₂*(s.L:ℝ)/(s.L:ℝ)^
        (actualOldOrdinaryEndOrder432 b₁+actualOldOrdinaryEndOrder432 b₂)
      let W:=fun d=>actualOldOrdinaryOriginalWeakPairWeighted432 N M s tail A B cut E xbase
        j₁ j₂ p₁ p₂ b₁ b₂ m₁ m₂ μ₁ μ₂ a u d c₁ e₁ c₂ e₂
      Summable W ∧ (∑'d:LiftVector,W d)≤M₁*M₂*
        (Real.exp ((η/4)*(U+8))*(25*C*(1+U)^2*Real.exp (4*(η/2)+(η/2)*U)*
          ∑'z:LiftVector,(1+(actualOrdinaryEllCoverLength432 z:ℝ))^2*
            Real.exp (-(η-η/2)*(actualOrdinaryEllCoverLength432 z:ℝ)))):=by
  obtain ⟨η,hη,K,hK,hS⟩:=actualOldOrdinaryOriginalFreePairPhysicalShell432 J
  refine ⟨η,hη,K,hK,?_⟩
  intro s tail hJ hAd hm hodd N M _ hNM A B cut E δ hδ hE xbase j₁ j₂ p₁ p₂ b₁ b₂ m₁ m₂ μ₁ μ₂ a u c₁ e₁ c₂ e₂ ha haw
  let R:ℝ:=(s.L:ℝ)*((actualOrdinaryEllCoverLength432 u:ℝ)/(s.L:ℝ)+8)
  let M₁:=if m₁ then 2*δ*R else 1
  let M₂:=if m₂ then 2*δ*R else 1
  have hR:0≤R:=by unfold R;positivity
  have hM₁:0≤M₁:=by unfold M₁;split <;> positivity
  have hM₂:0≤M₂:=by unfold M₂;split <;> positivity
  let V:=actualOldOrdinaryOriginalFreePairPhysicalWeighted432 s tail j₁ j₂ p₁ p₂ b₁ b₂ μ₁ μ₂ a u
  let W:=fun d=>actualOldOrdinaryOriginalWeakPairWeighted432 N M s tail A B cut E xbase
        j₁ j₂ p₁ p₂ b₁ b₂ m₁ m₂ μ₁ μ₂ a u d c₁ e₁ c₂ e₂
  have hV:=hS s tail hJ hAd hm hodd j₁ j₂ p₁ p₂ b₁ b₂ μ₁ μ₂ a u ha haw
  have hD(d:LiftVector):0≤W d ∧ W d≤M₁*M₂*V d:=
    actualOldOrdinaryOriginalWeakPairDom432 N M s hNM (hodd s (List.mem_cons_self ..)) tail A B cut E
      δ hδ hE xbase j₁ j₂ p₁ p₂ b₁ b₂ m₁ m₂ μ₁ μ₂ a u d c₁ e₁ c₂ e₂
  have hWs:Summable W:=Summable.of_nonneg_of_le (fun d=>(hD d).1) (fun d=>(hD d).2) (hV.1.mul_left _)
  refine ⟨hWs,?_⟩
  calc
    _≤∑'d:LiftVector,M₁*M₂*V d:=hWs.tsum_le_tsum (fun d=>(hD d).2) (hV.1.mul_left _)
    _=M₁*M₂*(∑'d:LiftVector,V d):=tsum_mul_left
    _≤_:=mul_le_mul_of_nonneg_left hV.2 (mul_nonneg hM₁ hM₂)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalWeakPairShell432
