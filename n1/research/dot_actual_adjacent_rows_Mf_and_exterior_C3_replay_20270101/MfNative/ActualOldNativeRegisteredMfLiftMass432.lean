import ActualOldNativeRegisteredMfScalarWeighted432
import ActualOrdinaryRegisteredRawPhysicalFiberCount432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)
variable (Ubar:Config N.val)(R:ℕ)
local notation "Fibre"=>HistDoubledTwo×Fin 3

theorem actualOldNativeRegisteredMfPhysicalFibreCard432:Fintype.card Fibre=36:=by decide

def actualOldNativeRegisteredMfPathWeightedAbs432(η:ℝ)(x:Site N.val)(z:LiftVector)(a b:Fibre):ℝ:=
  |actualOrdinaryMfPhysicalPath S step row (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)) z Ubar R x (actualA0OriginalNativeRawRegisteredRoute432 step x z)
    a.1 b.1 a.2 b.2| *
      Real.exp (η/(2*(step.L:ℝ))*((actualA0OriginalNativeRawRegisteredRoute432 step x z).length:ℝ))

variable (η K:ℝ)(hη:0<η)(hK:0≤K)
variable (hCoef:∀(x:Site N.val)(z:LiftVector)(a b:HistDoubledTwo),
  |actualPhysicalFourierCoefficient (restrictActualRealMomentum
    (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)))) z a b|≤
      K/(step.L:ℝ)^2*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))

theorem actualOldNativeRegisteredMfNativeCellHit432(x:Site N.val)(y:Site M.val)(z:LiftVector):
    registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z y↔
      ∀k,actualA0OriginalNativeRegisteredParent432 (M:=M) step x k+(z k:ZMod M.val)=
        actualA0OriginalNativeSiteCoord432 y k:=by
  unfold registeredCellHit nativeCenteredParent actualA0OriginalNativeRegisteredParent432
  have h:∀k,toNativeSite y k=actualA0OriginalNativeSiteCoord432 y k:=by
    intro k
    unfold toNativeSite
    rw [←actualA0OriginalNativeCoordinateVal432]
    exact ZMod.natCast_zmod_val _
  simp_rw [h]

include hNM hη hK hCoef in
theorem actualOldNativeRegisteredMfPathWeightedAbsPrice432(x:Site N.val)(z:LiftVector)(a b:Fibre):
    actualOldNativeRegisteredMfPathWeightedAbs432 step S row Ubar R η x z a b≤
      K/(step.L:ℝ)^2*Real.exp (2*η)*Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ)) :=
  actualOldNativeRegisteredMfScalarWeighted432 step hNM S row Ubar R η K hη hK x z a.1 b.1 a.2 b.2
    (hCoef x z a.1 b.1)


def actualOldNativeRegisteredMfRowLiftMass432(x:Site N.val)(z:LiftVector)(a:Fibre):ℝ:=
  ∑v∈(Finset.univ:Finset (Site M.val×Fibre)).filter
    (fun v=>registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z v.1),
      actualOldNativeRegisteredMfPathWeightedAbs432 step S row Ubar R η x z a v.2

def actualOldNativeRegisteredMfColLiftMass432(y:Site M.val)(z:LiftVector)(b:Fibre):ℝ:=
  ∑v∈(Finset.univ:Finset (Site N.val×Fibre)).filter
    (fun v=>registeredCellHit (nativeCenteredParent (m:=M.val) step.L v.1) z y),
      actualOldNativeRegisteredMfPathWeightedAbs432 step S row Ubar R η v.1 z v.2 b

/-- The unique physical coarse endpoint for each x,z is already
a registeredCellHit; the hit sum must not sum over that site twice. -/
def actualOldNativeRegisteredMfHitLiftMass432(q:Link N.val)(z:LiftVector):ℝ:=
  ∑v∈(Finset.univ:Finset (Site N.val×Fibre×Fibre)).filter
    (fun v=>q∈actualA0OriginalNativeRawRegisteredRouteReads432 step v.1 z),
      actualOldNativeRegisteredMfPathWeightedAbs432 step S row Ubar R η v.1 z v.2.1 v.2.2

include hNM hη hK hCoef

theorem actualOldNativeRegisteredMfRowLiftPrice432(x:Site N.val)(z:LiftVector)(a:Fibre):
    actualOldNativeRegisteredMfRowLiftMass432 (M:=M) step S row Ubar R η x z a≤36*(K/(step.L:ℝ)^2*Real.exp (2*η)*Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))):=by
  classical
  unfold actualOldNativeRegisteredMfRowLiftMass432
  let Q:Finset (Site M.val×Fibre):=Finset.univ.filter
    (fun v=>registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z v.1)
  have hc:Q.card=36:=by
    unfold Q
    simp_rw [actualOldNativeRegisteredMfNativeCellHit432 step]
    rw [actualOldRawRegisteredPhysicalCoarseFiberCard432,actualOldNativeRegisteredMfPhysicalFibreCard432]
  calc
    _≤∑v∈Q,(K/(step.L:ℝ)^2*Real.exp (2*η)*Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))):=Finset.sum_le_sum fun v _=>
      actualOldNativeRegisteredMfPathWeightedAbsPrice432 step hNM S row Ubar R η K hη hK hCoef x z a v.2
    _=_:=by rw [Finset.sum_const,nsmul_eq_mul,hc] <;> norm_num

theorem actualOldNativeRegisteredMfColLiftPrice432(y:Site M.val)(z:LiftVector)(b:Fibre):
    actualOldNativeRegisteredMfColLiftMass432 step S row Ubar R η y z b≤36*(step.L:ℝ)^4*(K/(step.L:ℝ)^2*Real.exp (2*η)*Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))):=by
  classical
  unfold actualOldNativeRegisteredMfColLiftMass432
  let Q:Finset (Site N.val×Fibre):=Finset.univ.filter
    (fun v=>registeredCellHit (nativeCenteredParent (m:=M.val) step.L v.1) z y)
  have hc:Q.card≤step.L^4*36:=by
    unfold Q
    simp_rw [actualOldNativeRegisteredMfNativeCellHit432 step]
    rw [←actualOldNativeRegisteredMfPhysicalFibreCard432]
    exact actualOldRawRegisteredPhysicalFineFiberCard432 step hNM y z
  calc
    _≤∑v∈Q,(K/(step.L:ℝ)^2*Real.exp (2*η)*Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))):=Finset.sum_le_sum fun v _=>
      actualOldNativeRegisteredMfPathWeightedAbsPrice432 step hNM S row Ubar R η K hη hK hCoef v.1 z v.2 b
    _=(Q.card:ℝ)*(K/(step.L:ℝ)^2*Real.exp (2*η)*Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))):=by rw [Finset.sum_const,nsmul_eq_mul]
    _≤(36*(step.L:ℝ)^4)*(K/(step.L:ℝ)^2*Real.exp (2*η)*Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))):=mul_le_mul_of_nonneg_right
      (by exact_mod_cast (hc.trans_eq (Nat.mul_comm _ _))) (by positivity)

theorem actualOldNativeRegisteredMfHitLiftPrice432(q:Link N.val)(z:LiftVector):
    actualOldNativeRegisteredMfHitLiftMass432 step S row Ubar R η q z≤
      1296*(step.L:ℝ)^5*(4+4/η)*K/(step.L:ℝ)^2*Real.exp (2*η)*
        Real.exp (-(η/4)*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
  classical
  unfold actualOldNativeRegisteredMfHitLiftMass432
  let Q:Finset (Site N.val×Fibre×Fibre):=Finset.univ.filter
    (fun v=>q∈actualA0OriginalNativeRawRegisteredRouteReads432 step v.1 z)
  have hc:Q.card≤step.L^4*(step.L*actualOrdinaryEllCoverLength432 z+4*step.L)*1296:=by
    have h:=actualOldRawRegisteredPhysicalHitFiberCard432 (A:=Fibre) (B:=Fibre) step hNM q z
    rw [actualOldNativeRegisteredMfPhysicalFibreCard432] at h
    norm_num at h
    exact h
  have hd:0≤(actualOrdinaryEllCoverLength432 z:ℝ):=by positivity
  have hExp:(actualOrdinaryEllCoverLength432 z:ℝ)≤(4/η)*Real.exp ((η/4)*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
    have h:=Real.add_one_le_exp ((η/4)*(actualOrdinaryEllCoverLength432 z:ℝ))
    calc
      _≤(4*Real.exp ((η/4)*(actualOrdinaryEllCoverLength432 z:ℝ)))/η:=(le_div_iff₀ hη).mpr (by linarith)
      _=_:=by ring
  have hPoly:(actualOrdinaryEllCoverLength432 z:ℝ)+4≤(4+4/η)*Real.exp ((η/4)*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
    have he:1≤Real.exp ((η/4)*(actualOrdinaryEllCoverLength432 z:ℝ)):=Real.one_le_exp (by positivity)
    nlinarith [hExp,mul_le_mul_of_nonneg_left he (by norm_num:(0:ℝ)≤4)]
  calc
    _≤∑v∈Q,(K/(step.L:ℝ)^2*Real.exp (2*η)*Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))):=Finset.sum_le_sum fun v _=>
      actualOldNativeRegisteredMfPathWeightedAbsPrice432 step hNM S row Ubar R η K hη hK hCoef v.1 z v.2.1 v.2.2
    _=(Q.card:ℝ)*(K/(step.L:ℝ)^2*Real.exp (2*η)*Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))):=by rw [Finset.sum_const,nsmul_eq_mul]
    _≤((step.L:ℝ)^4*((step.L:ℝ)*(actualOrdinaryEllCoverLength432 z:ℝ)+4*(step.L:ℝ))*1296)*(K/(step.L:ℝ)^2*Real.exp (2*η)*Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))):=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _=1296*(step.L:ℝ)^5*(K/(step.L:ℝ)^2)*Real.exp (2*η)*
        (Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))*((actualOrdinaryEllCoverLength432 z:ℝ)+4)):=by ring
    _≤1296*(step.L:ℝ)^5*(K/(step.L:ℝ)^2)*Real.exp (2*η)*
        (Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))*((4+4/η)*Real.exp ((η/4)*(actualOrdinaryEllCoverLength432 z:ℝ)))):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPoly (Real.exp_pos _).le) (by positivity)
    _=_:=by
      rw [show Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))*((4+4/η)*Real.exp ((η/4)*(actualOrdinaryEllCoverLength432 z:ℝ)))=
        (4+4/η)*(Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))*Real.exp ((η/4)*(actualOrdinaryEllCoverLength432 z:ℝ))) by ring,←Real.exp_add]
      have he:-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ)+(η/4)*(actualOrdinaryEllCoverLength432 z:ℝ)=-(η/4)*(actualOrdinaryEllCoverLength432 z:ℝ):=by ring
      rw [he]
      ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredMfNativeCellHit432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredMfPathWeightedAbsPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredMfRowLiftPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredMfColLiftPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredMfHitLiftPrice432
