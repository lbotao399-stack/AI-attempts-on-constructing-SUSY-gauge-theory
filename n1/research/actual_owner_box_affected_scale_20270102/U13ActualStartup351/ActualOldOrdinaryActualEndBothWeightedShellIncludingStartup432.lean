import ActualOldOrdinaryActualEndL2IncludingStartup432
import ActualOldOrdinaryShiftedPairWeightedShell432
/-! Actual reconstructed original Ep/Eh common fine-end contraction
with any sign choice for each endpoint's coarse cover read. One
actual shared residue shifted by true u and carry, not independent
cells. The sign choices act before the read; only the absolute
cover norm is even. Thus both original orientations are covered
without needing the unavailable historical path-lift byte source. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1500000

theorem actualOldOrdinaryActualEndBothWeightedShellIncludingStartup432(J:ℕ):
    ∃η:ℝ,0<η ∧ ∃K:Bool→ℝ,(∀b,0≤K b) ∧
      ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      ∀(j₁ j₂:Fin 4)(p₁ p₂ sign₁ sign₂ b₁ b₂:Bool)(μ₁ μ₂:Fin 4)(u:LiftVector),
      let a:ℝ:=η/2
      let U:ℝ:=(actualOrdinaryEllCoverLength432 u:ℝ)/(s.L:ℝ)
      let C:=16*K b₁*K b₂*(s.L:ℝ)/(s.L:ℝ)^
        (actualOldOrdinaryEndOrder432 b₁+actualOldOrdinaryEndOrder432 b₂)
      let f:=fun d=>actualOldOrdinaryActualEndOrderRead432 s tail j₁ p₁ b₁ μ₁
        (actualOldOrdinaryActualEndDisplacement432 sign₁ d)
      let g:=fun d=>actualOldOrdinaryActualEndOrderRead432 s tail j₂ p₂ b₂ μ₂
        (actualOldOrdinaryActualEndDisplacement432 sign₂ d)
      Summable (actualOldOrdinaryShiftedPairWeighted432 s.L s.hL u a f g) ∧
      (∑'z:LiftVector,actualOldOrdinaryShiftedPairWeighted432 s.L s.hL u a f g z)≤
      25*C*(1+U)^2*Real.exp (4*a+a*U)*
      ∑'z:LiftVector,(1+(actualOrdinaryEllCoverLength432 z:ℝ))^2*
        Real.exp (-(η-a)*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
  obtain ⟨η,hη,K,hK,hL2⟩:=actualOldOrdinaryActualEndL2IncludingStartup432 J
  refine ⟨η,hη,K,hK,?_⟩
  intro s tail hJ hA hm hodd j₁ j₂ p₁ p₂ sign₁ sign₂ b₁ b₂ μ₁ μ₂ u
  let L:=s.L
  let f:=fun d=>actualOldOrdinaryActualEndOrderRead432 s tail j₁ p₁ b₁ μ₁
    (actualOldOrdinaryActualEndDisplacement432 sign₁ d)
  let g:=fun d=>actualOldOrdinaryActualEndOrderRead432 s tail j₂ p₂ b₂ μ₂
    (actualOldOrdinaryActualEndDisplacement432 sign₂ d)
  let C:=16*K b₁*K b₂*(L:ℝ)/(L:ℝ)^
    (actualOldOrdinaryEndOrder432 b₁+actualOldOrdinaryEndOrder432 b₂)
  have hk1:0≤K b₁:=hK b₁
  have hk2:0≤K b₂:=hK b₂
  have hC:0≤C:=by dsimp only [C];positivity
  have hF(d:LiftVector):Real.sqrt (∑r:ActualOldOrdinaryFineCell432 L,‖f d r‖^2)≤
      K b₁*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))*Real.sqrt L/(L:ℝ)^actualOldOrdinaryEndOrder432 b₁:=by
    have hh:=hL2 s tail hJ hA hm hodd j₁ p₁ b₁ μ₁ (actualOldOrdinaryActualEndDisplacement432 sign₁ d)
    rw [actualOldOrdinaryActualEndDisplacementLength432 sign₁ d] at hh
    exact hh
  have hG(d:LiftVector):Real.sqrt (∑r:ActualOldOrdinaryFineCell432 L,‖g d r‖^2)≤
      K b₂*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))*Real.sqrt L/(L:ℝ)^actualOldOrdinaryEndOrder432 b₂:=by
    have hh:=hL2 s tail hJ hA hm hodd j₂ p₂ b₂ μ₂ (actualOldOrdinaryActualEndDisplacement432 sign₂ d)
    rw [actualOldOrdinaryActualEndDisplacementLength432 sign₂ d] at hh
    exact hh
  have hRaw(d:LiftVector):actualOldOrdinaryShiftedPairRaw432 L s.hL u f g d≤
      C*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ)):=by
    unfold actualOldOrdinaryShiftedPairRaw432
    apply (actualOldOrdinaryShiftedEndCellScale432 L s.hL u d
      (actualOldOrdinaryEndOrder432 b₁) (actualOldOrdinaryEndOrder432 b₂)
      (f d) g
      (K b₁*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ)))
      (fun q=>K b₂*Real.exp (-η*(actualOrdinaryEllCoverLength432 q:ℝ)))
      (mul_nonneg (hK _) (Real.exp_pos _).le)
      (fun _=>mul_nonneg (hK _) (Real.exp_pos _).le) (hF d) hG).trans
    have hsum:(∑b:Fin 4→Bool,K b₂*Real.exp (-η*(actualOrdinaryEllCoverLength432
        (d+actualOldOrdinaryCarryFromChoice432 L u b):ℝ)))≤16*K b₂:=by
      calc
        _≤∑b:Fin 4→Bool,K b₂:=by
          apply Finset.sum_le_sum;intro b _
          exact mul_le_of_le_one_right (hK _) (Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hη.le) (by positivity)))
        _=_:=by rw [Finset.sum_const,Finset.card_univ,actualOldOrdinaryFineShiftCarryRosterCard432,nsmul_eq_mul];norm_num
    calc
      _≤(K b₁*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ)))*(16*K b₂)*(L:ℝ)/
          (L:ℝ)^(actualOldOrdinaryEndOrder432 b₁+actualOldOrdinaryEndOrder432 b₂):=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity)) (by positivity)
      _=_:=by dsimp only [C];ring
  exact actualOldOrdinaryShiftedPairWeightedShell432 L s.hL u (η/2) η C
    (by positivity) (by linarith) hC f g hRaw
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryActualEndBothWeightedShellIncludingStartup432
