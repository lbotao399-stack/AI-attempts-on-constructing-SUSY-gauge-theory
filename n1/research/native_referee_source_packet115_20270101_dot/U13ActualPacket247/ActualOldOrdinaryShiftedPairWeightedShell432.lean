import ActualOldOrdinaryShiftedEndCellCauchy432
import ActualOldOrdinaryShiftCarryLength432
import ActualOldOrdinaryEndShellMoment432
/-! Weighted common-end physical coarse shell: actual signed u
carry, not independently selected shifted cell. The square
polynomial and exponential weight of the second actual endpoint
cost (1+|u|/L)^2 exp(a|u|/L) with spare original coarse contour.
Unweighted common-end bound is explicit, supplied by p244. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
set_option maxHeartbeats 1200000

def actualOldOrdinaryShiftedPairRaw432(L:ℕ)(hL:0<L)(u:LiftVector)
    (f g:LiftVector→ActualOldOrdinaryFineCell432 L→ℂ)(d:LiftVector):ℝ:=
  ∑r:ActualOldOrdinaryFineCell432 L,‖f d r‖*
    ‖g (d+actualOldOrdinaryFineShiftCarry432 L r.1 u)
      (actualOldOrdinarySpinShiftEquiv432 L hL u r)‖

def actualOldOrdinaryShiftedPairWeighted432(L:ℕ)(hL:0<L)(u:LiftVector)(a:ℝ)
    (f g:LiftVector→ActualOldOrdinaryFineCell432 L→ℂ)(d:LiftVector):ℝ:=
  ∑r:ActualOldOrdinaryFineCell432 L,
    let z:=d+actualOldOrdinaryFineShiftCarry432 L r.1 u
    (1+(actualOrdinaryEllCoverLength432 z:ℝ))^2*
      Real.exp (a*(actualOrdinaryEllCoverLength432 z:ℝ))*‖f d r‖*
      ‖g z (actualOldOrdinarySpinShiftEquiv432 L hL u r)‖

theorem actualOldOrdinaryShiftedPairWeightPointwise432(L:ℕ)(hL:0<L)(u d:LiftVector)(a:ℝ)(ha:0≤a)
    (r:ActualOldOrdinaryFineCell432 L):
    let z:=d+actualOldOrdinaryFineShiftCarry432 L r.1 u
    let D:ℝ:=actualOrdinaryEllCoverLength432 d
    let U:ℝ:=(actualOrdinaryEllCoverLength432 u:ℝ)/(L:ℝ)
    (1+(actualOrdinaryEllCoverLength432 z:ℝ))^2*Real.exp (a*(actualOrdinaryEllCoverLength432 z:ℝ))≤
      25*(1+U)^2*Real.exp (4*a+a*U)*(1+D)^2*Real.exp (a*D):=by
  dsimp only
  let z:=d+actualOldOrdinaryFineShiftCarry432 L r.1 u
  let D:ℝ:=actualOrdinaryEllCoverLength432 d
  let U:ℝ:=(actualOrdinaryEllCoverLength432 u:ℝ)/(L:ℝ)
  have hD:0≤D:=by dsimp [D];positivity
  have hU:0≤U:=by dsimp [U];positivity
  have hz:(actualOrdinaryEllCoverLength432 z:ℝ)≤D+U+4:=by
    have h:=actualOldOrdinaryCoverLengthAdd432 d (actualOldOrdinaryFineShiftCarry432 L r.1 u)
    have h':(actualOrdinaryEllCoverLength432 z:ℝ)≤D+
      (actualOrdinaryEllCoverLength432 (actualOldOrdinaryFineShiftCarry432 L r.1 u):ℝ):=by
      dsimp [z,D];exact_mod_cast h
    have hC:=actualOldOrdinaryShiftCarryLengthReal432 L hL r.1 u
    dsimp [U];linarith [h',hC]
  have hpoly:1+(actualOrdinaryEllCoverLength432 z:ℝ)≤5*(1+U)*(1+D):=by
    nlinarith [hz,mul_nonneg hU hD]
  have hExp:Real.exp (a*(actualOrdinaryEllCoverLength432 z:ℝ))≤
    Real.exp (4*a+a*U)*Real.exp (a*D):=by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hz ha]
  calc
    _≤(5*(1+U)*(1+D))^2*(Real.exp (4*a+a*U)*Real.exp (a*D)):=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hpoly 2) hExp (by positivity) (by positivity)
    _=_:=by ring

theorem actualOldOrdinaryShiftedPairWeightedShell432(L:ℕ)(hL:0<L)(u:LiftVector)(a η C:ℝ)
    (ha:0≤a)(hη:a<η)(hC:0≤C)(f g:LiftVector→ActualOldOrdinaryFineCell432 L→ℂ)
    (hPair:∀d,actualOldOrdinaryShiftedPairRaw432 L hL u f g d≤C*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))):
    let U:ℝ:=(actualOrdinaryEllCoverLength432 u:ℝ)/(L:ℝ)
    Summable (actualOldOrdinaryShiftedPairWeighted432 L hL u a f g) ∧
    (∑'d:LiftVector,actualOldOrdinaryShiftedPairWeighted432 L hL u a f g d)≤
      25*C*(1+U)^2*Real.exp (4*a+a*U)*
      ∑'d:LiftVector,(1+(actualOrdinaryEllCoverLength432 d:ℝ))^2*
        Real.exp (-(η-a)*(actualOrdinaryEllCoverLength432 d:ℝ)):=by
  dsimp only
  let U:ℝ:=(actualOrdinaryEllCoverLength432 u:ℝ)/(L:ℝ)
  let K:ℝ:=25*C*(1+U)^2*Real.exp (4*a+a*U)
  have hK:0≤K:=by dsimp [K];positivity
  have hg:=actualOldOrdinaryEndShellMoment432 (η-a) (by linarith)
  have hB(d:LiftVector):actualOldOrdinaryShiftedPairWeighted432 L hL u a f g d≤
      K*((1+(actualOrdinaryEllCoverLength432 d:ℝ))^2*
        Real.exp (-(η-a)*(actualOrdinaryEllCoverLength432 d:ℝ))):=by
    let D:ℝ:=actualOrdinaryEllCoverLength432 d
    let M:ℝ:=25*(1+U)^2*Real.exp (4*a+a*U)*(1+D)^2*Real.exp (a*D)
    have hM:0≤M:=by dsimp [M];positivity
    unfold actualOldOrdinaryShiftedPairWeighted432
    calc
      _≤∑r:ActualOldOrdinaryFineCell432 L,M*(‖f d r‖*
        ‖g (d+actualOldOrdinaryFineShiftCarry432 L r.1 u)
          (actualOldOrdinarySpinShiftEquiv432 L hL u r)‖):=by
        apply Finset.sum_le_sum;intro r _
        have h:=actualOldOrdinaryShiftedPairWeightPointwise432 L hL u d a ha r
        calc
          _≤M*‖f d r‖*‖g (d+actualOldOrdinaryFineShiftCarry432 L r.1 u)
            (actualOldOrdinarySpinShiftEquiv432 L hL u r)‖:=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (norm_nonneg _)
          _=_:=by ring
      _=M*actualOldOrdinaryShiftedPairRaw432 L hL u f g d:=by
        unfold actualOldOrdinaryShiftedPairRaw432;rw [Finset.mul_sum]
      _≤M*(C*Real.exp (-η*D)):=mul_le_mul_of_nonneg_left (hPair d) hM
      _=_:=by
        dsimp [M,K,D]
        rw [show 25*(1+U)^2*Real.exp (4*a+a*U)*(1+(actualOrdinaryEllCoverLength432 d:ℝ))^2*
          Real.exp (a*(actualOrdinaryEllCoverLength432 d:ℝ))*(C*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ)))=
          25*C*(1+U)^2*Real.exp (4*a+a*U)*(1+(actualOrdinaryEllCoverLength432 d:ℝ))^2*
          (Real.exp (a*(actualOrdinaryEllCoverLength432 d:ℝ))*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))) by ring]
        rw [←Real.exp_add,show a*(actualOrdinaryEllCoverLength432 d:ℝ)+ -η*(actualOrdinaryEllCoverLength432 d:ℝ)=
          -(η-a)*(actualOrdinaryEllCoverLength432 d:ℝ) by ring]
        ring
  have h0:∀d,0≤actualOldOrdinaryShiftedPairWeighted432 L hL u a f g d:=by
    intro d;unfold actualOldOrdinaryShiftedPairWeighted432;positivity
  have hs:=Summable.of_nonneg_of_le h0 hB (hg.mul_left K)
  refine ⟨hs,?_⟩
  have h:=hs.tsum_le_tsum hB (hg.mul_left K)
  rwa [tsum_mul_left] at h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryShiftedPairWeightPointwise432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryShiftedPairWeightedShell432
