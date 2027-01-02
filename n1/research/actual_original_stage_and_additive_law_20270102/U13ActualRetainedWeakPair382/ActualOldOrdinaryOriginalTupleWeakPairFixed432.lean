import ActualOldOrdinaryOriginalTupleWeakPairShell432
/-! Choose the actual tuple weak-pair constants once from the
fixed-J theorem, before all actual widths, periods, histories,
owner sectors and local choices. The owner receiver consumes
these same constants, not a post-period existential. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators
set_option maxHeartbeats 1000000

def actualOldOrdinaryOriginalTupleWeakPairRate432(J:ℕ):ℝ:=
  Classical.choose (actualOldOrdinaryOriginalTupleWeakPairShell432 J)

def actualOldOrdinaryOriginalTupleWeakPairConstant432(J:ℕ):Bool→ℝ:=
  Classical.choose (Classical.choose_spec (actualOldOrdinaryOriginalTupleWeakPairShell432 J)).2
theorem actualOldOrdinaryOriginalTupleWeakPairFixed432(J:ℕ):
    let η:=actualOldOrdinaryOriginalTupleWeakPairRate432 J
    let K:=actualOldOrdinaryOriginalTupleWeakPairConstant432 J
    0<η ∧ (∀b,0≤K b) ∧
      ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀q∈s::tail,q.L%2=1)→
      ∀(N M:ℕ)[NeZero N],N=s.L*M→
      ∀(A B:Config N)(cut:Fin 4→ZMod N)
      (E:Finset (Link N))(δ:ℝ),0≤δ→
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
      let W:=fun d=>actualOldOrdinaryOriginalWeakPairWeighted432 N M s tail
        (actualOldOrdinaryOriginalTupleField432 A) (actualOldOrdinaryOriginalTupleField432 B)
        cut (actualOldOrdinaryOriginalFunctionReadSet432 E) xbase
        j₁ j₂ p₁ p₂ b₁ b₂ m₁ m₂ μ₁ μ₂ a u d c₁ e₁ c₂ e₂
      Summable W ∧ (∑'d:LiftVector,W d)≤M₁*M₂*
        (Real.exp ((η/4)*(U+8))*(25*C*(1+U)^2*Real.exp (4*(η/2)+(η/2)*U)*
          ∑'z:LiftVector,(1+(actualOrdinaryEllCoverLength432 z:ℝ))^2*
            Real.exp (-(η-η/2)*(actualOrdinaryEllCoverLength432 z:ℝ)))) :=by
  exact ⟨(Classical.choose_spec (actualOldOrdinaryOriginalTupleWeakPairShell432 J)).1,
    Classical.choose_spec (Classical.choose_spec (actualOldOrdinaryOriginalTupleWeakPairShell432 J)).2⟩
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalTupleWeakPairFixed432
