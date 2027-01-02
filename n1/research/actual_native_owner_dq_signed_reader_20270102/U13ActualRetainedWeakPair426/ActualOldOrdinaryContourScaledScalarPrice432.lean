import ActualOldOrdinaryContourScalarGeometric432
/-! Actual corrector scalar Fourier weight at a≤η/(2L³) using
exact 4-dimensional integer shell sum. D=K L², weighted lift
sum O_J(L¹⁰), full mixed cell count then O_J(L¹⁴). -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
set_option maxHeartbeats 1500000
def actualOldOrdinaryContourScalarF432(η K L:ℝ)(d:LiftVector):ℝ:=
  K*L^2*Real.exp (-(η/L^2)*(actualOrdinaryEllCoverLength432 d:ℝ))
def actualOldOrdinaryContourScalarC432(η K:ℝ):ℝ:=
  K*Real.exp (2*η)*(2*Real.exp (η/2)/(η/2))^4
theorem actualOldOrdinaryContourScaledScalarPrice432(η K L a:ℝ)(hη:0<η)(hK:0≤K)(hL:1≤L)(ha:0≤a)
    (haL:a≤η/(2*L^3)):
    let P:=fun d:LiftVector=>actualOldOrdinaryContourScalarF432 η K L d*
      Real.exp (a*L*(actualOrdinaryEllCoverLength432 d+4))
    Summable P ∧ (∑'d:LiftVector,P d)≤actualOldOrdinaryContourScalarC432 η K*L^10:=by
  let P:=fun d:LiftVector=>actualOldOrdinaryContourScalarF432 η K L d*
      Real.exp (a*L*(actualOrdinaryEllCoverLength432 d+4))
  let C:=K*Real.exp (2*η)*L^2
  let f:=fun d:LiftVector=>Real.exp (-((η/2)/L^2)*(actualOrdinaryEllCoverLength432 d:ℝ))
  have hL0:0<L:=by linarith
  have hL2:1≤L^2:=by nlinarith
  have hAL:a*L≤η/(2*L^2):=by
    have hh:=mul_le_mul_of_nonneg_right haL hL0.le
    have he:η/(2*L^3)*L=η/(2*L^2):=by field_simp [hL0.ne'] <;> ring
    exact hh.trans_eq he
  have hA4:4*(a*L)≤2*η:=by
    calc
      _≤4*(η/(2*L^2)):=by linarith
      _≤_:=by
        have hh:η/(2*L^2)≤η/2:=by
          rw [show η/(2*L^2)=(η/2)/L^2 by ring]
          exact div_le_self (by positivity) hL2
        linarith
  have hp(d:LiftVector):0≤P d:=by unfold P actualOldOrdinaryContourScalarF432;positivity
  have hb(d:LiftVector):P d≤C*f d:=by
    let D:ℝ:=actualOrdinaryEllCoverLength432 d
    have hD:0≤D:=by dsimp [D];positivity
    have he:-(η/L^2)*D+a*L*(D+4)≤2*η-((η/2)/L^2)*D:=by
      have hh:=mul_le_mul_of_nonneg_right hAL hD
      rw [show η/(2*L^2)=(η/2)/L^2 by ring] at hh
      rw [show η/L^2=2*((η/2)/L^2) by ring]
      nlinarith [hh,hA4]
    dsimp [P,actualOldOrdinaryContourScalarF432,C,f]
    calc
      _=K*L^2*Real.exp (-(η/L^2)*D+a*L*(D+4)):=by rw [Real.exp_add];ring
      _≤K*L^2*Real.exp (2*η-((η/2)/L^2)*D):=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
      _=_:=by rw [sub_eq_add_neg,Real.exp_add];dsimp [D];ring
  have hs:Summable f:=by
    unfold f
    simpa [actualOldOrdinaryContourLiftNormEq432] using actualOldLiftExpGeometricSummable432 ((η/2)/L^2) (by positivity)
  have hs':Summable (fun d=>C*f d):=hs.mul_left _
  have ht:=Summable.of_nonneg_of_le hp hb hs'
  refine ⟨ht,(ht.tsum_le_tsum hb hs').trans ?_⟩
  rw [tsum_mul_left]
  have hF:(∑'d,f d)≤(2*Real.exp (η/2)/(η/2))^4*L^8:=by
    unfold f
    simpa [actualOldOrdinaryContourLiftNormEq432] using actualOldScaledExpLiftSumBound432 (η/2) L (by positivity) hL
  exact (mul_le_mul_of_nonneg_left hF (by dsimp [C];positivity)).trans_eq (by dsimp [C,actualOldOrdinaryContourScalarC432];ring)
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryContourScaledScalarPrice432
