import ActualOldOrdinaryOriginalFreePathWeightBoth432
/-! Actual historical direct free path physical shell with both
original path-length factors and exact common endpoint sign.
Before all L at fixed J (m≥1), 0/1 original scalar coefficient
difference, actual common carry. No independent signed orientation
and no generic free coefficient/price callback. AP/group factors
not differentiated here; actual direct scalar term only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1500000

def actualOldOrdinaryOriginalFreePairPhysicalWeighted432(s:ActualOrdinaryHistoryStep)
    (tail:List ActualOrdinaryHistoryStep)(j₁ j₂:Fin 4)(p₁ p₂ b₁ b₂:Bool)
    (μ₁ μ₂:Fin 4)(a:ℝ)(u d:LiftVector):ℝ:=
  ∑r:ActualOldOrdinaryFineCell432 s.L,
    let c:=actualOldOrdinaryFineShiftCarry432 s.L r.1 u
    let z:=d+c
    let r':=actualOldOrdinarySpinShiftEquiv432 s.L s.hL u r
    let d₁:=actualOldOrdinaryActualEndDisplacement432 (!p₁) d
    let d₂:=actualOldOrdinaryActualEndDisplacement432 (!p₂) z
    let ℓ₁:=actualOrdinaryEllCoverLength432 (actualOldOrdinaryOriginalFreeLift432 s.L r.1 d₁ p₁)
    let ℓ₂:=actualOrdinaryEllCoverLength432 (actualOldOrdinaryOriginalFreeLift432 s.L r'.1 d₂ p₂)
    (1+(actualOrdinaryEllCoverLength432 z:ℝ))^2*
      Real.exp (a*((ℓ₁+ℓ₂:ℕ):ℝ))*
      ‖actualOldOrdinaryActualEndOrderRead432 s tail j₁ p₁ b₁ μ₁ d₁ r‖*
      ‖actualOldOrdinaryActualEndOrderRead432 s tail j₂ p₂ b₂ μ₂ d₂ r'‖

theorem actualOldOrdinaryOriginalFreePairPhysicalShell432(J:ℕ):
    ∃η:ℝ,0<η ∧ ∃K:Bool→ℝ,(∀b,0≤K b) ∧
      ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀q∈s::tail,q.L%2=1)→
      ∀(j₁ j₂:Fin 4)(p₁ p₂ b₁ b₂:Bool)(μ₁ μ₂:Fin 4)(a:ℝ)(u:LiftVector),
      0≤a→a*(s.L:ℝ)≤η/4→
      let U:ℝ:=(actualOrdinaryEllCoverLength432 u:ℝ)/(s.L:ℝ)
      let C:=16*K b₁*K b₂*(s.L:ℝ)/(s.L:ℝ)^
        (actualOldOrdinaryEndOrder432 b₁+actualOldOrdinaryEndOrder432 b₂)
      let W:=actualOldOrdinaryOriginalFreePairPhysicalWeighted432 s tail j₁ j₂ p₁ p₂ b₁ b₂ μ₁ μ₂ a u
      Summable W ∧ (∑'d:LiftVector,W d)≤
        Real.exp ((η/4)*(U+8))*(25*C*(1+U)^2*Real.exp (4*(η/2)+(η/2)*U)*
          ∑'z:LiftVector,(1+(actualOrdinaryEllCoverLength432 z:ℝ))^2*
            Real.exp (-(η-η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))):=by
  obtain ⟨η,hη,K,hK,hShell⟩:=actualOldOrdinaryActualEndBothWeightedShellIncludingStartup432 J
  refine ⟨η,hη,K,hK,?_⟩
  intro s tail hJ hAd hm hodd j₁ j₂ p₁ p₂ b₁ b₂ μ₁ μ₂ a u ha haw
  let U:ℝ:=(actualOrdinaryEllCoverLength432 u:ℝ)/(s.L:ℝ)
  let factor:=Real.exp ((η/4)*(U+8))
  let f:=fun d=>actualOldOrdinaryActualEndOrderRead432 s tail j₁ p₁ b₁ μ₁
    (actualOldOrdinaryActualEndDisplacement432 (!p₁) d)
  let g:=fun d=>actualOldOrdinaryActualEndOrderRead432 s tail j₂ p₂ b₂ μ₂
    (actualOldOrdinaryActualEndDisplacement432 (!p₂) d)
  let P:=actualOldOrdinaryShiftedPairWeighted432 s.L s.hL u (η/2) f g
  let W:=actualOldOrdinaryOriginalFreePairPhysicalWeighted432 s tail j₁ j₂ p₁ p₂ b₁ b₂ μ₁ μ₂ a u
  have hP:=hShell s tail hJ hAd hm hodd j₁ j₂ p₁ p₂ (!p₁) (!p₂) b₁ b₂ μ₁ μ₂ u
  have hPs:Summable P:=hP.1
  have hdom(d:LiftVector):W d≤factor*P d:=by
    unfold W actualOldOrdinaryOriginalFreePairPhysicalWeighted432 P actualOldOrdinaryShiftedPairWeighted432
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    let c:=actualOldOrdinaryFineShiftCarry432 s.L r.1 u
    let z:=d+c
    let r':=actualOldOrdinarySpinShiftEquiv432 s.L s.hL u r
    let ℓ₁:=actualOrdinaryEllCoverLength432 (actualOldOrdinaryOriginalFreeLift432 s.L r.1
      (actualOldOrdinaryActualEndDisplacement432 (!p₁) d) p₁)
    let ℓ₂:=actualOrdinaryEllCoverLength432 (actualOldOrdinaryOriginalFreeLift432 s.L r'.1
      (actualOldOrdinaryActualEndDisplacement432 (!p₂) z) p₂)
    have hw:Real.exp (a*((ℓ₁+ℓ₂:ℕ):ℝ))≤factor*Real.exp ((η/2)*(actualOrdinaryEllCoverLength432 z:ℝ)):=
      actualOldOrdinaryOriginalFreePathWeightBoth432 s.L s.hL (hodd s (List.mem_cons_self ..))
        r.1 d u p₁ p₂ a η ha hη haw
    change (1+(actualOrdinaryEllCoverLength432 z:ℝ))^2*Real.exp (a*((ℓ₁+ℓ₂:ℕ):ℝ))*
      ‖f d r‖*‖g z r'‖≤factor*((1+(actualOrdinaryEllCoverLength432 z:ℝ))^2*
      Real.exp ((η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))*‖f d r‖*‖g z r'‖)
    calc
      _≤(1+(actualOrdinaryEllCoverLength432 z:ℝ))^2*(factor*Real.exp ((η/2)*(actualOrdinaryEllCoverLength432 z:ℝ)))*
        ‖f d r‖*‖g z r'‖:=by gcongr
      _=_:=by ring
  have hW0(d:LiftVector):0≤W d:=by
    unfold W actualOldOrdinaryOriginalFreePairPhysicalWeighted432
    exact Finset.sum_nonneg fun _ _=>by positivity
  have hWs:Summable W:=Summable.of_nonneg_of_le hW0 hdom (hPs.mul_left factor)
  refine ⟨hWs,?_⟩
  calc
    _≤∑'d:LiftVector,factor*P d:=hWs.tsum_le_tsum hdom (hPs.mul_left factor)
    _=factor*(∑'d:LiftVector,P d):=tsum_mul_left
    _≤_:=mul_le_mul_of_nonneg_left hP.2 (Real.exp_pos _).le
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalFreePairPhysicalShell432
