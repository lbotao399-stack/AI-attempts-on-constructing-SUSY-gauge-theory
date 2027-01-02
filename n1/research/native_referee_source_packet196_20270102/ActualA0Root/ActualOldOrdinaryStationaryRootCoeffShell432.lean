import ActualOldOrdinaryStationaryRootedFaceShell432
import ActualOldOrdinaryStationaryWindingShell432
import ActualOldOrdinaryStationaryLiftRootedSignedEval432
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
variable {N:ℕ}[NeZero N]
def actualOldOrdinaryStationaryFaceCoeffMass432(b:Fin 4→Bool)(x:Site N)(j:Fin 4)(a:ℝ)(c:LiftVector→ℝ)(d:LiftVector):ℝ:=
  |c d| * actualOldOrdinaryStationaryFaceRosterWeight432 a (actualOldOrdinaryStationaryRootHits432 b x (endSigned x (canonicalRoute d),j))
def actualOldOrdinaryStationaryWindingCoeffMass432(b:Fin 4→Bool)(x:Site N)(j:Fin 4)(a:ℝ)(c:LiftVector→ℝ)(d:LiftVector):ℝ:=
  let q:=actualOldOrdinaryStationaryWroute432 b x (endSigned x (canonicalRoute d),j)
  |c d| * ((q.length:ℝ)*Real.exp (a*q.length))
theorem actualOldOrdinaryStationaryRootCoeffAbs432(c:LiftVector→ℝ)(B η:ℝ)(hB:0≤B)(hη:0<η)
    (hCap:∀d,|c d|≤B*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))):
    Summable (fun d=>|c d|):=by
  apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _) _ ((actualOldOrdinaryEndShellMoment432 η hη).mul_left B)
  intro d
  have hD:0≤(actualOrdinaryEllCoverLength432 d:ℝ):=by positivity
  calc
    _≤B*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ)):=hCap d
    _=B*(1*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))):=by ring
    _≤B*((1+(actualOrdinaryEllCoverLength432 d:ℝ))^2*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)) hB
theorem actualOldOrdinaryStationaryFaceCoeffShell432(b:Fin 4→Bool)(x:Site N)(j:Fin 4)(a η B:ℝ)(ha:0≤a)(hη:6*a<η)(hB:0≤B)(c:LiftVector→ℝ)
    (hCap:∀d,|c d|≤B*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))):
    Summable (actualOldOrdinaryStationaryFaceCoeffMass432 b x j a c) ∧
      (∑'d,actualOldOrdinaryStationaryFaceCoeffMass432 b x j a c d)≤B*(36*Real.exp (8*a)*∑'d:LiftVector,(1+(actualOrdinaryEllCoverLength432 d:ℝ))^2*Real.exp (-(η-6*a)*(actualOrdinaryEllCoverLength432 d:ℝ))):=by
  let f:=actualOldOrdinaryStationaryFaceCoeffMass432 b x j a c
  let W:=fun d:LiftVector=>actualOldOrdinaryStationaryFaceRosterWeight432 a (actualOldOrdinaryStationaryRootHits432 b x (endSigned x (canonicalRoute d),j))
  let g:=fun d:LiftVector=>Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))*W d
  have hG:Summable g ∧ (∑'d,g d)≤36*Real.exp (8*a)*∑'d:LiftVector,(1+(actualOrdinaryEllCoverLength432 d:ℝ))^2*Real.exp (-(η-6*a)*(actualOrdinaryEllCoverLength432 d:ℝ)):=actualOldOrdinaryStationaryRootedFaceShell432 b x j a η ha hη
  have hW(d):0≤W d:=actualOldOrdinaryStationaryRootHitsWeightNonneg432 _ _
  have hf0(d):0≤f d:=mul_nonneg (abs_nonneg _) (hW d)
  have hdom(d):f d≤B*g d:=by
    change |c d| * W d≤B*(Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))*W d)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hCap d) (hW d)
  have hf:=Summable.of_nonneg_of_le hf0 hdom (hG.1.mul_left B)
  refine ⟨hf,?_⟩
  calc
    _≤∑'d,B*g d:=hf.tsum_le_tsum hdom (hG.1.mul_left B)
    _=B*(∑'d,g d):=tsum_mul_left
    _≤_:=mul_le_mul_of_nonneg_left hG.2 hB
theorem actualOldOrdinaryStationaryWindingCoeffShell432(b:Fin 4→Bool)(x:Site N)(j:Fin 4)(a η B:ℝ)(ha:0≤a)(hη:4*a<η)(hB:0≤B)(c:LiftVector→ℝ)
    (hCap:∀d,|c d|≤B*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))):
    Summable (actualOldOrdinaryStationaryWindingCoeffMass432 b x j a c) ∧
      (∑'d,actualOldOrdinaryStationaryWindingCoeffMass432 b x j a c d)≤B*(2*Real.exp (2*a+η/2)*Real.exp (-η*(N:ℝ)/4)*∑'d:LiftVector,(1+(actualOrdinaryEllCoverLength432 d:ℝ))^2*Real.exp (-(η/2-2*a)*(actualOrdinaryEllCoverLength432 d:ℝ))):=by
  let q:=fun d:LiftVector=>actualOldOrdinaryStationaryWroute432 b x (endSigned x (canonicalRoute d),j)
  let f:=actualOldOrdinaryStationaryWindingCoeffMass432 b x j a c
  let W:=fun d:LiftVector=>(q d).length*Real.exp (a*(q d).length)
  let g:=fun d:LiftVector=>Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))*W d
  have hG0:=actualOldOrdinaryStationaryWindingShell432 b x j a η ha hη
  have hgEq:(fun d=>Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))*(q d).length*Real.exp (a*(q d).length))=g:=by
    funext d
    dsimp [g,W]
    ring
  have hG:Summable g ∧ (∑'d,g d)≤2*Real.exp (2*a+η/2)*Real.exp (-η*(N:ℝ)/4)*∑'d:LiftVector,(1+(actualOrdinaryEllCoverLength432 d:ℝ))^2*Real.exp (-(η/2-2*a)*(actualOrdinaryEllCoverLength432 d:ℝ)):=by
    convert hG0 using 1 <;> rw [hgEq]
  have hW(d):0≤W d:=by dsimp [W];positivity
  have hf0(d):0≤f d:=mul_nonneg (abs_nonneg _) (hW d)
  have hdom(d):f d≤B*g d:=by
    change |c d| * W d≤B*(Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))*W d)
    calc
      |c d| * W d ≤ (B*Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ)))*W d := mul_le_mul_of_nonneg_right (hCap d) (hW d)
      _ = _ := by ring
  have hf:=Summable.of_nonneg_of_le hf0 hdom (hG.1.mul_left B)
  refine ⟨hf,?_⟩
  calc
    _≤∑'d,B*g d:=hf.tsum_le_tsum hdom (hG.1.mul_left B)
    _=B*(∑'d,g d):=tsum_mul_left
    _≤_:=mul_le_mul_of_nonneg_left hG.2 hB
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryRootCoeffAbs432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryFaceCoeffShell432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryStationaryWindingCoeffShell432
