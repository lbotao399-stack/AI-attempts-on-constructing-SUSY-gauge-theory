import ActualOldRegisteredMfNativeCompleteReads432
import ActualOrdinaryRegisteredRawPhysicalFiberCount432
import ActualOldRegisteredSameLevelAbsoluteSums432
import ActualOrdinaryMfCellRootCap432

/-! Literal positive weighted physical M_f path prices on the actual
registered shifted raw source. The coefficient is the original
MfCell, not A0. The actual corrected analytic Fourier receipt comes
from actualOrdinaryMfCellFourierDecay432 with its true hA/hS/hMf.
External original imports are absent in this native DAG, hence
source-only. Strict native geometry is a separate donor. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
noncomputable section

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)
variable (Ubar:Config N.val)(R:ℕ)
local notation "Fibre"=>HistDoubledTwo×Fin 3
local notation "path" x z=>actualA0OriginalNativeRawRegisteredRoute432 step x z
local notation "r" x=>actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)
local notation "len" z=>(actualOrdinaryEllCoverLength432 z:ℝ)

theorem actualOldRegisteredMfPhysicalFibreCard432:Fintype.card Fibre=36:=by decide

def actualOldRegisteredMfPathWeightedAbs432(η:ℝ)(x:Site N.val)(z:LiftVector)(a b:Fibre):ℝ:=
  |actualOrdinaryMfPhysicalPath S step row (r x) z Ubar R x (path x z)
    a.1 b.1 a.2 b.2|*
      Real.exp (η/(2*(step.L:ℝ))*((path x z).length:ℝ))

variable (η K:ℝ)(hη:0<η)(hK:0≤K)
variable (hCoef:∀(x:Site N.val)(z:LiftVector)(a b:HistDoubledTwo),
  |actualPhysicalFourierCoefficient (restrictActualRealMomentum
    (actualOrdinaryMfCell S step row (r x))) z a b|≤
      K/(step.L:ℝ)^2*Real.exp (-η*len z))
local notation "P" z=>K/(step.L:ℝ)^2*Real.exp (2*η)*Real.exp (-(η/2)*len z)

include hNM hη hK hCoef

theorem actualOldRegisteredMfPathWeightedAbsPrice432(x:Site N.val)(z:LiftVector)(a b:Fibre):
    actualOldRegisteredMfPathWeightedAbs432 step S row Ubar R η x z a b≤P z:=by
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hPath:(path x z).length≤step.L*actualOrdinaryEllCoverLength432 z+4*step.L:=by
    rw [←actualA0OriginalNativeRouteReadLength432 x (path x z)]
    exact actualA0OriginalNativeRawRegisteredRouteReadLength432 step hNM x z
  have hLen:((path x z).length:ℝ)≤(step.L:ℝ)*len z+4*(step.L:ℝ):=by exact_mod_cast hPath
  have hExp:Real.exp (η/(2*(step.L:ℝ))*((path x z).length:ℝ))≤
    Real.exp (2*η)*Real.exp ((η/2)*len z):=by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      _≤η/(2*(step.L:ℝ))*((step.L:ℝ)*len z+4*(step.L:ℝ)):=
        mul_le_mul_of_nonneg_left hLen (by positivity)
      _=_:=by field_simp;ring
  unfold actualOldRegisteredMfPathWeightedAbs432 actualOrdinaryMfPhysicalPath
    actualPrescribedGaugePathCoefficient
  split
  · rw [abs_mul]
    have hScalar:=hCoef x z a.1 b.1
    have hAd:=actualOldGaugeTransportAbs432 Ubar x (path x z) a.2 b.2
    calc
      _≤((K/(step.L:ℝ)^2*Real.exp (-η*len z))*1)*
        (Real.exp (2*η)*Real.exp ((η/2)*len z)):=
        mul_le_mul (mul_le_mul hScalar hAd (abs_nonneg _) (by positivity)) hExp
          (Real.exp_pos _).le (by positivity)
      _=_:=by
        rw [mul_one,show (K/(step.L:ℝ)^2*Real.exp (-η*len z))*
          (Real.exp (2*η)*Real.exp ((η/2)*len z))=
          K/(step.L:ℝ)^2*Real.exp (2*η)*(Real.exp (-η*len z)*Real.exp ((η/2)*len z)) by ring,
          ←Real.exp_add]
        congr 1;ring_nf
  · simp
    positivity

omit hNM hη hK hCoef

def actualOldRegisteredMfRowLiftMass432(x:Site N.val)(z:LiftVector)(a:Fibre):ℝ:=
  ∑v∈(Finset.univ:Finset (Site M.val×Fibre)).filter
    (fun v=>registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z v.1),
      actualOldRegisteredMfPathWeightedAbs432 step S row Ubar R η x z a v.2

def actualOldRegisteredMfColLiftMass432(y:Site M.val)(z:LiftVector)(b:Fibre):ℝ:=
  ∑v∈(Finset.univ:Finset (Site N.val×Fibre)).filter
    (fun v=>registeredCellHit (nativeCenteredParent (m:=M.val) step.L v.1) z y),
      actualOldRegisteredMfPathWeightedAbs432 step S row Ubar R η v.1 z v.2 b

/-- The unique physical coarse endpoint for each x,z is already
a registeredCellHit; the hit sum must not sum over that site twice. -/
def actualOldRegisteredMfHitLiftMass432(q:Link N.val)(z:LiftVector):ℝ:=
  ∑v∈(Finset.univ:Finset (Site N.val×Fibre×Fibre)).filter
    (fun v=>q∈actualA0OriginalNativeRawRegisteredRouteReads432 step v.1 z),
      actualOldRegisteredMfPathWeightedAbs432 step S row Ubar R η v.1 z v.2.1 v.2.2

include hNM hη hK hCoef

theorem actualOldRegisteredMfRowLiftPrice432(x:Site N.val)(z:LiftVector)(a:Fibre):
    actualOldRegisteredMfRowLiftMass432 step S row Ubar R η x z a≤36*P z:=by
  classical
  unfold actualOldRegisteredMfRowLiftMass432
  let Q:Finset (Site M.val×Fibre):=Finset.univ.filter
    (fun v=>registeredCellHit (nativeCenteredParent (m:=M.val) step.L x) z v.1)
  have hc:Q.card=36:=by
    unfold Q
    simp_rw [actualOldRegisteredMfNativeCellHit432 step]
    rw [actualOldRawRegisteredPhysicalCoarseFiberCard432,actualOldRegisteredMfPhysicalFibreCard432]
  calc
    _≤∑v∈Q,P z:=Finset.sum_le_sum fun v _=>
      actualOldRegisteredMfPathWeightedAbsPrice432 step hNM S row Ubar R η K hη hK hCoef x z a v.2
    _=_:=by rw [Finset.sum_const,nsmul_eq_mul,hc];norm_num

theorem actualOldRegisteredMfColLiftPrice432(y:Site M.val)(z:LiftVector)(b:Fibre):
    actualOldRegisteredMfColLiftMass432 step S row Ubar R η y z b≤36*(step.L:ℝ)^4*P z:=by
  classical
  unfold actualOldRegisteredMfColLiftMass432
  let Q:Finset (Site N.val×Fibre):=Finset.univ.filter
    (fun v=>registeredCellHit (nativeCenteredParent (m:=M.val) step.L v.1) z y)
  have hc:Q.card≤step.L^4*36:=by
    unfold Q
    simp_rw [actualOldRegisteredMfNativeCellHit432 step]
    rw [←actualOldRegisteredMfPhysicalFibreCard432]
    exact actualOldRawRegisteredPhysicalFineFiberCard432 step hNM y z
  calc
    _≤∑v∈Q,P z:=Finset.sum_le_sum fun v _=>
      actualOldRegisteredMfPathWeightedAbsPrice432 step hNM S row Ubar R η K hη hK hCoef v.1 z v.2 b
    _=(Q.card:ℝ)*P z:=by rw [Finset.sum_const,nsmul_eq_mul]
    _≤(36*(step.L:ℝ)^4)*P z:=mul_le_mul_of_nonneg_right
      (by exact_mod_cast (hc.trans_eq (Nat.mul_comm _ _))) (by positivity)

theorem actualOldRegisteredMfHitLiftPrice432(q:Link N.val)(z:LiftVector):
    actualOldRegisteredMfHitLiftMass432 step S row Ubar R η q z≤
      1296*(step.L:ℝ)^5*(4+4/η)*K/(step.L:ℝ)^2*Real.exp (2*η)*
        Real.exp (-(η/4)*len z):=by
  classical
  unfold actualOldRegisteredMfHitLiftMass432
  let Q:Finset (Site N.val×Fibre×Fibre):=Finset.univ.filter
    (fun v=>q∈actualA0OriginalNativeRawRegisteredRouteReads432 step v.1 z)
  have hc:Q.card≤step.L^4*(step.L*actualOrdinaryEllCoverLength432 z+4*step.L)*1296:=by
    have h:=actualOldRawRegisteredPhysicalHitFiberCard432 (A:=Fibre) (B:=Fibre) step hNM q z
    simpa [Q,actualOldRegisteredMfPhysicalFibreCard432] using h
  have hd:0≤len z:=by positivity
  have hExp:len z≤(4/η)*Real.exp ((η/4)*len z):=by
    have h:=Real.add_one_le_exp ((η/4)*len z)
    calc
      _≤(4*Real.exp ((η/4)*len z))/η:=(le_div_iff₀ hη).mpr (by linarith)
      _=_:=by ring
  have hPoly:len z+4≤(4+4/η)*Real.exp ((η/4)*len z):=by
    have he:1≤Real.exp ((η/4)*len z):=Real.one_le_exp (by positivity)
    nlinarith [hExp,mul_le_mul_of_nonneg_left he (by norm_num:(0:ℝ)≤4)]
  calc
    _≤∑v∈Q,P z:=Finset.sum_le_sum fun v _=>
      actualOldRegisteredMfPathWeightedAbsPrice432 step hNM S row Ubar R η K hη hK hCoef v.1 z v.2.1 v.2.2
    _=(Q.card:ℝ)*P z:=by rw [Finset.sum_const,nsmul_eq_mul]
    _≤((step.L:ℝ)^4*((step.L:ℝ)*len z+4*(step.L:ℝ))*1296)*P z:=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _=1296*(step.L:ℝ)^5*(K/(step.L:ℝ)^2)*Real.exp (2*η)*
        (Real.exp (-(η/2)*len z)*(len z+4)):=by ring
    _≤1296*(step.L:ℝ)^5*(K/(step.L:ℝ)^2)*Real.exp (2*η)*
        (Real.exp (-(η/2)*len z)*((4+4/η)*Real.exp ((η/4)*len z))):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPoly (Real.exp_pos _).le) (by positivity)
    _=_:=by
      rw [show Real.exp (-(η/2)*len z)*((4+4/η)*Real.exp ((η/4)*len z))=
        (4+4/η)*(Real.exp (-(η/2)*len z)*Real.exp ((η/4)*len z)) by ring,←Real.exp_add]
      have he:-(η/2)*len z+(η/4)*len z=-(η/4)*len z:=by ring
      rw [he]
      ring

end
end Step17Source.Occupied.Marked
