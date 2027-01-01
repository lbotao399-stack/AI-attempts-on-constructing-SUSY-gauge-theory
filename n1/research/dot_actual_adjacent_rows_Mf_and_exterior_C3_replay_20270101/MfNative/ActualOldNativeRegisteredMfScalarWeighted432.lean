import ActualOrdinaryRegisteredRawCenteredCoordinate432
import ActualOldOrdinaryPositiveRowCore432
import ActualOldRegisteredGaugeAbsoluteReturnCore432

/-! Actual registered mixed M_f scalar from the recovered exact corrected
T/J/core and literal copied Ubar path. Strict native receipt conditional only
on the actual scalar Fourier coefficient bound. No A0 numerical substitution. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedPathStokes948
  XuGap.ActualPhysicalFlatSymbolEntry851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)
local notation "r" x=>actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)

theorem actualOldNativeRegisteredMfResidue432(x:Site N.val):
    registeredResidue step.L step.hL x=actualA0OriginalNativeRegisteredResidue432 step x:=rfl

theorem actualOldNativeRegisteredMfRoute432(x:Site N.val)(z:LiftVector):
    canonicalRoute (registeredMixedDisplacement step.L (r x) z)=actualA0OriginalNativeRawRegisteredRoute432 step x z:=rfl

theorem actualOldNativeRegisteredMfTransportAbs432(Ubar:Config N.val)(x:Site N.val)(z:LiftVector)(a b:Fin 3):
    |gaugeTransportEntry Ubar x (actualA0OriginalNativeRawRegisteredRoute432 step x z) a b|≤1:=by
  exact actualOldNativeAdjointEntryAbs432 (signedTransport Ubar x (actualA0OriginalNativeRawRegisteredRoute432 step x z)) a b

theorem actualOldNativeRegisteredMfScalarRead432(Ubar Ubar':Config N.val)(R:ℕ)
    (x:Site N.val)(z:LiftVector)(a b:HistDoubledTwo)(ca cb:Fin 3)
    (h:∀e∈actualA0OriginalNativeRawRegisteredRouteReads432 step x z,Ubar e=Ubar' e):
    actualOrdinaryMfPhysicalPath S step row (r x) z Ubar R x (actualA0OriginalNativeRawRegisteredRoute432 step x z) a b ca cb=
      actualOrdinaryMfPhysicalPath S step row (r x) z Ubar' R x (actualA0OriginalNativeRawRegisteredRoute432 step x z) a b ca cb:=by
  unfold actualOrdinaryMfPhysicalPath actualPrescribedGaugePathCoefficient gaugeTransportEntry
  rw [actualA0OriginalNativeRawRegisteredTransportRead432 step Ubar Ubar' x z h]

include hNM in
theorem actualOldNativeRegisteredMfScalarWeighted432(Ubar:Config N.val)(R:ℕ)
    (η K:ℝ)(hη:0<η)(hK:0≤K)
    (x:Site N.val)(z:LiftVector)(a b:HistDoubledTwo)(ca cb:Fin 3)
    (hCoef:|actualPhysicalFourierCoefficient (restrictActualRealMomentum
       (actualOrdinaryMfCell S step row (r x))) z a b|≤
       K/(step.L:ℝ)^2*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))):
    |actualOrdinaryMfPhysicalPath S step row (r x) z Ubar R x (actualA0OriginalNativeRawRegisteredRoute432 step x z) a b ca cb| *
      Real.exp (η/(2*(step.L:ℝ))*((actualA0OriginalNativeRawRegisteredRoute432 step x z).length:ℝ))≤
      K/(step.L:ℝ)^2*Real.exp (2*η)*Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  have hPath:(actualA0OriginalNativeRawRegisteredRoute432 step x z).length≤step.L*actualOrdinaryEllCoverLength432 z+4*step.L:=by
    rw [←actualA0OriginalNativeRouteReadLength432 x (actualA0OriginalNativeRawRegisteredRoute432 step x z)]
    exact actualA0OriginalNativeRawRegisteredRouteReadLength432 step hNM x z
  have hLen:((actualA0OriginalNativeRawRegisteredRoute432 step x z).length:ℝ)≤(step.L:ℝ)*(actualOrdinaryEllCoverLength432 z:ℝ)+4*(step.L:ℝ):=by exact_mod_cast hPath
  have hExp:Real.exp (η/(2*(step.L:ℝ))*((actualA0OriginalNativeRawRegisteredRoute432 step x z).length:ℝ))≤
    Real.exp (2*η)*Real.exp ((η/2)*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      _≤η/(2*(step.L:ℝ))*((step.L:ℝ)*(actualOrdinaryEllCoverLength432 z:ℝ)+4*(step.L:ℝ)):=
        mul_le_mul_of_nonneg_left hLen (by positivity)
      _=_:=by field_simp;ring
  unfold actualOrdinaryMfPhysicalPath actualPrescribedGaugePathCoefficient
  split
  · rw [abs_mul]
    have hAd:=actualOldNativeRegisteredMfTransportAbs432 step Ubar x z ca cb
    calc
      _≤((K/(step.L:ℝ)^2*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))*1)*
        (Real.exp (2*η)*Real.exp ((η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))):=
          mul_le_mul (mul_le_mul hCoef hAd (abs_nonneg _) (by positivity)) hExp
            (Real.exp_pos _).le (by positivity)
      _=_:=by
        rw [mul_one,show (K/(step.L:ℝ)^2*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))*
          (Real.exp (2*η)*Real.exp ((η/2)*(actualOrdinaryEllCoverLength432 z:ℝ)))=
          K/(step.L:ℝ)^2*Real.exp (2*η)*(Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))*Real.exp ((η/2)*(actualOrdinaryEllCoverLength432 z:ℝ))) by ring,
          ←Real.exp_add]
        congr 2;ring
  · simp
    positivity

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredMfResidue432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredMfRoute432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredMfTransportAbs432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredMfScalarRead432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredMfScalarWeighted432
