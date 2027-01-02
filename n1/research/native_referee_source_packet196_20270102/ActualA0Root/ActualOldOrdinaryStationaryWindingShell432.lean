import ActualOldOrdinaryStationaryRootedGeometry432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N:ℕ}[NeZero N]
theorem actualOldOrdinaryStationaryWindingScarceAll432(b:Fin 4→Bool)(x:Site N)(d:LiftVector)(j:Fin 4)
    (hw:actualOldOrdinaryStationaryWindingDigit432 b x (endSigned x (canonicalRoute d),j)≠0):N≤2*actualOrdinaryEllCoverLength432 d+2:=by
  by_cases hN:1<N
  · exact actualOldOrdinaryStationaryWindingScarce432 hN b x d j hw
  · omega
theorem actualOldOrdinaryStationaryWindingLiftWeight432(b:Fin 4→Bool)(x:Site N)(d:LiftVector)(j:Fin 4)(a η:ℝ)(ha:0≤a)(hη:0<η):
    let q:=actualOldOrdinaryStationaryWroute432 b x (endSigned x (canonicalRoute d),j)
    let D:ℝ:=actualOrdinaryEllCoverLength432 d
    Real.exp (-η*D)*(q.length:ℝ)*Real.exp (a*q.length)≤
      2*Real.exp (2*a+η/2)*Real.exp (-η*(N:ℝ)/4)*(1+D)*Real.exp (-(η/2-2*a)*D):=by
  intro q D
  by_cases hw:actualOldOrdinaryStationaryWindingDigit432 b x (endSigned x (canonicalRoute d),j)=0
  · have hq:q=[]:=by dsimp [q,actualOldOrdinaryStationaryWroute432,axisRoute];simp [hw]
    rw [hq];simp only [List.length_nil,Nat.cast_zero,mul_zero,zero_mul];positivity
  · have hN' : (N:ℝ)≤2*D+2:=by dsimp [D]; exact_mod_cast actualOldOrdinaryStationaryWindingScarceAll432 b x d j hw
    have hlen : (q.length:ℝ)≤2*D+2:=by dsimp [q,D]; exact_mod_cast (actualOldOrdinaryStationaryWrouteLength432 b x (endSigned x (canonicalRoute d),j)).trans (actualOldOrdinaryStationaryRootLoopLiftLength432 b x d j)
    have hD:0≤D:=by dsimp [D];positivity
    have hE:Real.exp (a*q.length)≤Real.exp (a*(2*D+2)):=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlen ha)
    have hrare:Real.exp (-η*D/2)≤Real.exp (η/2-η*(N:ℝ)/4):=Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hN' hη.le])
    calc
      _≤Real.exp (-η*D)*(2*D+2)*Real.exp (a*(2*D+2)):=mul_le_mul (mul_le_mul_of_nonneg_left hlen (by positivity)) hE (by positivity) (by positivity)
      _=(2*(1+D))*(Real.exp (-η*D)*Real.exp (a*(2*D+2))):=by ring
      _=(2*(1+D))*Real.exp (2*a)*Real.exp (-η*D/2)*Real.exp (-(η/2-2*a)*D):=by
        rw [←Real.exp_add,show -η*D+a*(2*D+2)=2*a+(-η*D/2)+(-(η/2-2*a)*D) by ring,Real.exp_add,Real.exp_add];ring
      _≤(2*(1+D))*Real.exp (2*a)*Real.exp (η/2-η*(N:ℝ)/4)*Real.exp (-(η/2-2*a)*D):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrare (by positivity)) (by positivity)
      _=_:=by rw [show η/2-η*(N:ℝ)/4=η/2+(-η*(N:ℝ)/4) by ring,Real.exp_add,Real.exp_add];ring
theorem actualOldOrdinaryStationaryWindingShell432(b:Fin 4→Bool)(x:Site N)(j:Fin 4)(a η:ℝ)(ha:0≤a)(hη:4*a<η):
    let f:=fun d:LiftVector=>let q:=actualOldOrdinaryStationaryWroute432 b x (endSigned x (canonicalRoute d),j); Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))*(q.length:ℝ)*Real.exp (a*q.length)
    Summable f ∧ (∑'d,f d)≤2*Real.exp (2*a+η/2)*Real.exp (-η*(N:ℝ)/4)*∑'d:LiftVector,(1+(actualOrdinaryEllCoverLength432 d:ℝ))^2*Real.exp (-(η/2-2*a)*(actualOrdinaryEllCoverLength432 d:ℝ)):=by
  intro f
  let g:=fun d:LiftVector=>(1+(actualOrdinaryEllCoverLength432 d:ℝ))^2*Real.exp (-(η/2-2*a)*(actualOrdinaryEllCoverLength432 d:ℝ))
  let B:=2*Real.exp (2*a+η/2)*Real.exp (-η*(N:ℝ)/4)
  have hη0:0<η:=by linarith
  have hf0(d):0≤f d:=by dsimp [f];positivity
  have hdom(d):f d≤B*g d:=by
    let D:ℝ:=actualOrdinaryEllCoverLength432 d
    have hD:0≤D:=by dsimp[D];positivity
    have hpoly:1+D≤(1+D)^2:=by nlinarith
    calc
      _≤B*(1+D)*Real.exp (-(η/2-2*a)*D):=actualOldOrdinaryStationaryWindingLiftWeight432 b x d j a η ha hη0
      _≤B*(1+D)^2*Real.exp (-(η/2-2*a)*D):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly (by dsimp [B];positivity)) (by positivity)
      _=B*g d:=by dsimp [B,g,D];ring
  have hg:Summable g:=actualOldOrdinaryEndShellMoment432 (η/2-2*a) (by linarith)
  have hf:Summable f:=Summable.of_nonneg_of_le hf0 hdom (hg.mul_left B)
  refine ⟨hf,?_⟩
  have h:=hf.tsum_le_tsum hdom (hg.mul_left B)
  rw [tsum_mul_left] at h
  exact h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryWindingScarceAll432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryWindingLiftWeight432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryWindingShell432
