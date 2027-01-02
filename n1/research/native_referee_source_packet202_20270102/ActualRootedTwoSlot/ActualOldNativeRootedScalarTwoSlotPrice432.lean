import ActualOldNativeRootedScalarQuadratic432
import ActualOldOrdinaryStationaryRootCoeffShell432
import Mathlib.Topology.Algebra.InfiniteSum.Real
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeAdditiveAxialCurl851
open scoped BigOperators
variable {N:ℕ}[NeZero N]
/-- Full literal one-slot roster length, counting true signed faces
and winding paths.  Both parts refer to the same fixed root. -/
def actualOldNativeScalarRootFullWeight432(b:Fin 4→Bool)(x:Site N)(j:Fin 4)(a:ℝ)(d:LiftVector):ℝ:=
  let e:Link N:=(endSigned x (canonicalRoute d),j)
  let q:=actualOldOrdinaryStationaryWroute432 b x e
  actualOldOrdinaryStationaryFaceRosterWeight432 a (actualOldOrdinaryStationaryRootHits432 b x e)+
    (q.length:ℝ)*Real.exp (a*q.length)
theorem actualOldNativeScalarRootFullWeightNonneg432(b:Fin 4→Bool)(x:Site N)(j:Fin 4)(a:ℝ)(d:LiftVector):
    0≤actualOldNativeScalarRootFullWeight432 b x j a d:=by
  unfold actualOldNativeScalarRootFullWeight432
  exact add_nonneg (actualOldOrdinaryStationaryRootHitsWeightNonneg432 _ _) (by positivity)
def actualOldNativeScalarRootFullShell432(b:Fin 4→Bool)(x:Site N)(j:Fin 4)(a η:ℝ)(d:LiftVector):ℝ:=
  Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))*actualOldNativeScalarRootFullWeight432 b x j a d
theorem actualOldNativeScalarRootFullShell432_summable(b:Fin 4→Bool)(x:Site N)(j:Fin 4)(a η:ℝ)
    (ha:0≤a)(hη:6*a<η):
    Summable (actualOldNativeScalarRootFullShell432 b x j a η) ∧
      (∑'d,actualOldNativeScalarRootFullShell432 b x j a η d)≤
      36*Real.exp (8*a)*(∑'d:LiftVector,(1+(actualOrdinaryEllCoverLength432 d:ℝ))^2*Real.exp (-(η-6*a)*(actualOrdinaryEllCoverLength432 d:ℝ)))+
      2*Real.exp (2*a+η/2)*Real.exp (-η*(N:ℝ)/4)*(∑'d:LiftVector,(1+(actualOrdinaryEllCoverLength432 d:ℝ))^2*Real.exp (-(η/2-2*a)*(actualOrdinaryEllCoverLength432 d:ℝ))):=by
  let f:=fun d:LiftVector=>Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))*
    actualOldOrdinaryStationaryFaceRosterWeight432 a (actualOldOrdinaryStationaryRootHits432 b x (endSigned x (canonicalRoute d),j))
  let g:=fun d:LiftVector=>let q:=actualOldOrdinaryStationaryWroute432 b x (endSigned x (canonicalRoute d),j)
    Real.exp (-η*(actualOrdinaryEllCoverLength432 d:ℝ))*(q.length:ℝ)*Real.exp (a*q.length)
  have hf:=actualOldOrdinaryStationaryRootedFaceShell432 b x j a η ha hη
  have hg:=actualOldOrdinaryStationaryWindingShell432 b x j a η ha (by linarith)
  have hEq:actualOldNativeScalarRootFullShell432 b x j a η=fun d=>f d+g d:=by
    funext d
    unfold actualOldNativeScalarRootFullShell432 actualOldNativeScalarRootFullWeight432
    dsimp [f,g]
    ring
  rw [hEq]
  refine ⟨hf.1.add hg.1,?_⟩
  rw [Summable.tsum_add hf.1 hg.1]
  exact add_le_add hf.2 hg.2
/-- Literal two-slot bank before abs aggregation. All four face/winding
products are paid at once by the same pair of original lifted labels.
The exact original stationary Hessian supplies the joint exponential cap;
no assertion is made about its value before that input is registered. -/
def actualOldNativeScalarTwoSlotMass432(b:Fin 4→Bool)(x:Site N)(j k:Fin 4)(a:ℝ)
    (T:LiftVector→LiftVector→ℝ)(de:LiftVector×LiftVector):ℝ:=
  |T de.1 de.2| * actualOldNativeScalarRootFullWeight432 b x j a de.1*
    actualOldNativeScalarRootFullWeight432 b x k a de.2
theorem actualOldNativeScalarTwoSlotPrice432(b:Fin 4→Bool)(x:Site N)(j k:Fin 4)(a η C:ℝ)
    (ha:0≤a)(hη:6*a<η)(hC:0≤C)(T:LiftVector→LiftVector→ℝ)
    (hCap:∀d e,|T d e|≤C*Real.exp (-η*((actualOrdinaryEllCoverLength432 d:ℝ)+
      (actualOrdinaryEllCoverLength432 e:ℝ)))):
    Summable (actualOldNativeScalarTwoSlotMass432 b x j k a T) ∧
      (∑'de,actualOldNativeScalarTwoSlotMass432 b x j k a T de)≤
        C*(∑'d,actualOldNativeScalarRootFullShell432 b x j a η d)*
          (∑'e,actualOldNativeScalarRootFullShell432 b x k a η e):=by
  let f:=actualOldNativeScalarRootFullShell432 b x j a η
  let g:=actualOldNativeScalarRootFullShell432 b x k a η
  have hf:Summable f:=(actualOldNativeScalarRootFullShell432_summable b x j a η ha hη).1
  have hg:Summable g:=(actualOldNativeScalarRootFullShell432_summable b x k a η ha hη).1
  have hf0(d):0≤f d:=mul_nonneg (by positivity) (actualOldNativeScalarRootFullWeightNonneg432 _ _ _ _ _)
  have hg0(d):0≤g d:=mul_nonneg (by positivity) (actualOldNativeScalarRootFullWeightNonneg432 _ _ _ _ _)
  let h:=fun de:LiftVector×LiftVector=>C*f de.1*g de.2
  have hh0:0≤h:=fun de=>mul_nonneg (mul_nonneg hC (hf0 de.1)) (hg0 de.2)
  have hTsum(d:LiftVector):(∑' e,h (d,e))=(C*f d)*(∑' e,g e):=by
    change (∑'e:LiftVector,(C*f d)*g e)=_
    exact tsum_mul_left
  have hh:Summable h:=by
    apply (summable_prod_of_nonneg hh0).mpr
    refine ⟨fun d=>hg.mul_left (C*f d),?_⟩
    simp_rw [hTsum]
    exact (hf.mul_left C).mul_right _
  have hmass0(de):0≤actualOldNativeScalarTwoSlotMass432 b x j k a T de:=
    mul_nonneg (mul_nonneg (abs_nonneg _) (actualOldNativeScalarRootFullWeightNonneg432 _ _ _ _ _))
      (actualOldNativeScalarRootFullWeightNonneg432 _ _ _ _ _)
  have hdom(de):actualOldNativeScalarTwoSlotMass432 b x j k a T de≤h de:=by
    unfold actualOldNativeScalarTwoSlotMass432
    calc
      _≤(C*Real.exp (-η*((actualOrdinaryEllCoverLength432 de.1:ℝ)+(actualOrdinaryEllCoverLength432 de.2:ℝ))))*
          actualOldNativeScalarRootFullWeight432 b x j a de.1*actualOldNativeScalarRootFullWeight432 b x k a de.2:=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCap _ _) (actualOldNativeScalarRootFullWeightNonneg432 _ _ _ _ _))
          (actualOldNativeScalarRootFullWeightNonneg432 _ _ _ _ _)
      _=h de:=by
        dsimp [h,f,g,actualOldNativeScalarRootFullShell432]
        rw [show -η*((actualOrdinaryEllCoverLength432 de.1:ℝ)+(actualOrdinaryEllCoverLength432 de.2:ℝ))=
          -η*(actualOrdinaryEllCoverLength432 de.1:ℝ)+ -η*(actualOrdinaryEllCoverLength432 de.2:ℝ) by ring,Real.exp_add]
        ring
  have hm:=Summable.of_nonneg_of_le hmass0 hdom hh
  refine ⟨hm,?_⟩
  calc
    _≤∑'de,h de:=hm.tsum_le_tsum hdom hh
    _=C*(∑'d,f d)*(∑'e,g e):=by
      rw [hh.tsum_prod' (fun d=>hg.mul_left (C*f d))]
      simp_rw [hTsum]
      rw [tsum_mul_right,tsum_mul_left]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScalarRootFullShell432_summable
#print axioms Step17Source.Occupied.Marked.actualOldNativeScalarTwoSlotPrice432
