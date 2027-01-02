import ActualOldOrdinaryStationaryRootedHits432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N:ℕ}[NeZero N]
theorem actualOldOrdinaryStationaryRootedFaceShell432(b:Fin 4→Bool)(x:Site N)(j:Fin 4)(a η:ℝ)(ha:0≤a)(hη:6*a<η):
    let f:=fun d:LiftVector=>Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))*actualOldOrdinaryStationaryFaceRosterWeight432 a (actualOldOrdinaryStationaryRootHits432 b x (endSigned x (canonicalRoute d),j))
    Summable f ∧ (∑'d,f d)≤36*Real.exp (8*a)*∑'d:LiftVector,(1+(actualOrdinaryEllCoverLength432 d:ℝ))^2*Real.exp (-(η-6*a)*(actualOrdinaryEllCoverLength432 d:ℝ)):=by
  intro f
  let g:=fun d:LiftVector=>(1+(actualOrdinaryEllCoverLength432 d:ℝ))^2*Real.exp (-(η-6*a)*(actualOrdinaryEllCoverLength432 d:ℝ))
  let B:=36*Real.exp (8*a)
  have hf0(d):0≤f d:=mul_nonneg (Real.exp_nonneg _) (actualOldOrdinaryStationaryRootHitsWeightNonneg432 _ _)
  have hdom(d):f d≤B*g d:=by
    let D:ℝ:=actualOrdinaryEllCoverLength432 d
    calc
      _≤Real.exp (-η*D)*(36*(1+D)^2*Real.exp (8*a)*Real.exp (6*a*D)):=mul_le_mul_of_nonneg_left (actualOldOrdinaryStationaryRootHitsLiftWeight432 b x d j a ha) (by positivity)
      _=B*g d:=by dsimp [B,g,D];rw [show -(η-6*a)*(actualOrdinaryEllCoverLength432 d:ℝ)=-η*(actualOrdinaryEllCoverLength432 d:ℝ)+6*a*(actualOrdinaryEllCoverLength432 d:ℝ) by ring,Real.exp_add];ring
  have hg:Summable g:=actualOldOrdinaryEndShellMoment432 (η-6*a) (by linarith)
  have hf:Summable f:=Summable.of_nonneg_of_le hf0 hdom (hg.mul_left B)
  refine ⟨hf,?_⟩
  have h:=hf.tsum_le_tsum hdom (hg.mul_left B)
  rw [tsum_mul_left] at h
  exact h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryRootedFaceShell432
