import ActualOldOrdinaryActualEndL2StripAllOrders432
import ActualOldOrdinaryFiniteVectorContourL2
import ActualOldOrdinaryActualEndOrderRead432
import ActualOldOrdinaryFineCellIntegrable432
/-! Genuine reconstructed original ordinary/startup free end
L² price for all m=J−1≥1, including startup m=1. Actual complex
Parseval and retained selected-axis denominator pay first fine
difference. Exact original signed physical coefficients from p338.
No statement equating the missing historical curved bare path
bank automatically with this reconstructed flat free symbol. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open Matrix Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 1400000

theorem actualOldOrdinaryActualEndL2IncludingStartup432(J:ℕ):
    ∃η:ℝ,0<η ∧ ∃K:Bool→ℝ,(∀b,0≤K b) ∧
      ∀(s:ActualOrdinaryHistoryStep)(tail:List ActualOrdinaryHistoryStep),s.J=J→
      ActualOldOrdinarySpinAdmitted432 (s::tail)→1≤s.J-1→(∀a∈s::tail,a.L%2=1)→
      ∀(j:Fin 4)(particle b:Bool)(μ:Fin 4)(d:LiftVector),
      Real.sqrt (∑r:ActualOldOrdinaryFineCell432 s.L,
        ‖actualOldOrdinaryActualEndOrderRead432 s tail j particle b μ d r‖^2)≤
        K b*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))*Real.sqrt s.L/
          (s.L:ℝ)^actualOldOrdinaryEndOrder432 b:=by
  obtain ⟨w,K0,K1,hw,hK0,hK1,hP⟩:=actualOldOrdinaryActualEndL2StripAllOrders432 J
  let η:=w/2
  let K:=fun b:Bool=>if b then K1 else K0
  have hη:0<η:=by dsimp [η];positivity
  have hηw:η<w:=by dsimp [η];linarith
  have hK:∀b,0≤K b:=by intro b;cases b <;> assumption
  refine ⟨η,hη,K,hK,?_⟩
  intro s tail hJ hAd hm hodd j particle b μ d
  let F:=actualOldOrdinaryActualEndAlias432 s tail j particle
  let d':=actualOldOrdinaryActualEndDisplacement432 particle d
  have hh:=hP s tail hJ hAd hm hodd j particle
  have he(r:ActualOldOrdinaryFineCell432 s.L):actualOldOrdinaryActualEndOrderRead432 s tail j particle b μ d r=
      actualOldOrdinaryEndOrderRead432 s.L s.hL F b μ d' r:=
    actualOldOrdinaryActualEndOrderReadRealizes432 s tail hodd j particle b μ d r
  simp_rw [he]
  have hlen:actualOrdinaryEllCoverLength432 d'=actualOrdinaryEllCoverLength432 d:=
    actualOldOrdinaryActualEndDisplacementLength432 particle d
  cases b with
  | false=>
    have h0:=actualOldOrdinaryFiniteVectorContourL2
      (fun r:ActualOldOrdinaryFineCell432 s.L=>actualOldOrdinaryEndAliasSymbol432 s.L F r)
      η w (K0*Real.sqrt s.L) hη hηw (by positivity) hh.1 hh.2.1
      (fun p hp=>(hh.2.2 p hp μ).1) d'
    rw [hlen] at h0
    have h0':Real.sqrt (∑r:ActualOldOrdinaryFineCell432 s.L,‖actualOldOrdinaryEndAliasPhysical432 s.L F r d'‖^2)≤_:=h0
    change Real.sqrt (∑r:ActualOldOrdinaryFineCell432 s.L,‖actualOldOrdinaryEndAliasPhysical432 s.L F r d'‖^2)≤_
    simp only [K,actualOldOrdinaryEndOrder432,Bool.false_eq_true,if_false,pow_zero,div_one]
    exact h0'.trans_eq (by ring)
  | true=>
    let f:=fun r:ActualOldOrdinaryFineCell432 s.L=>actualOldOrdinaryEndAliasDifferenceSymbol432 s.L s.hL F r μ
    have hfA(r):DifferentiableOn ℂ (f r) (actualHistoryComplexBox432 w):=
      (actualOldOrdinaryFineDifferenceSeam432 s.L s.hL F r μ w hh.1 hh.2.1).1
    have hfS(r):ActualPhysicalScalarLocalSeam432 (f r) w:=
      (actualOldOrdinaryFineDifferenceSeam432 s.L s.hL F r μ w hh.1 hh.2.1).2
    have h1:=actualOldOrdinaryFiniteVectorContourL2 f η w (K1/Real.sqrt s.L) hη hηw
      (by positivity) hfA hfS (fun p hp=>(hh.2.2 p hp μ).2) d'
    rw [hlen] at h1
    change Real.sqrt (∑r:ActualOldOrdinaryFineCell432 s.L,
      ‖actualOldOrdinaryEndAliasPhysicalDiff432 s.L s.hL F r μ d'‖^2)≤_
    have hd(r:ActualOldOrdinaryFineCell432 s.L):actualOldOrdinaryEndAliasPhysicalDiff432 s.L s.hL F r μ d'=
      actualPhysicalScalarComplexCoeff432 (fun p:Momentum=>f r (fun i=>(p i:ℂ))) d':=
      actualOldOrdinaryEndPhysicalDiffEq432 s.L s.hL F r μ d'
        (actualOldOrdinaryFineCellIntegrable432 s.L w hw F hh.1 _ _)
        (actualOldOrdinaryFineCellIntegrable432 s.L w hw F hh.1 _ _)
    simp_rw [hd]
    have hLr:0<(s.L:ℝ):=by exact_mod_cast s.hL
    have hsq:0<Real.sqrt (s.L:ℝ):=Real.sqrt_pos.2 hLr
    change _≤K1*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))*Real.sqrt s.L/(s.L:ℝ)^1
    exact h1.trans_eq (by
      rw [pow_one]
      field_simp [hLr.ne',hsq.ne']
      rw [Real.sq_sqrt hLr.le]
      all_goals ring)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryActualEndL2IncludingStartup432
