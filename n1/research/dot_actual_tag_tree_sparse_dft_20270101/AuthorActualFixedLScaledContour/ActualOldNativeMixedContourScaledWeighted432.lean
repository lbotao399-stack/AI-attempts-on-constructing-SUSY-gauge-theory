import ActualOldNativeActualWeakPhysicalEntry432
import ActualOldNativeGaugeTransportScaledJet432
import ActualOldNativeMixedContourJetWeightedRows432
import ActualOldNativeContourWeightedMoment432
/-! True actual mixed Mf contour in t-scaled fine-link insertion,
weighted row and column bounds at fixed actual L before periods.
The original L^-2 coefficient and exact L^4 endpoint multiplicity
remain visible. The derivative length price is explicitly L-dependent;
the stronger before-L crossing-only reduction is a separate theorem. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators ContDiff
local instance (p:Prop):Decidable p:=Classical.propDecidable p
local notation "Fibre"=>HistDoubledTwo×Fin 3

theorem actualOldNativeMixedContourScaledWeighted432(K:ℕ):
    ∃C D:ℝ,1≤C∧1≤D∧∀(N M:ℕ+)[NeZero N.val][NeZero M.val],
      ∀(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
      (V:Config N.val)(R k:ℕ)(t η ρ Kc:ℝ),
      N.val=step.L*M.val→k≤K→0<t→0<η→0≤ρ→ρ≤η/4→0≤Kc→
      (∀r z a b,actualOldMixedCoeffWeight432 S step row r z a b≤
        Kc/(step.L:ℝ)^2*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))→
      let P:=Kc/(step.L:ℝ)^2*C*(3*(2*(step.L:ℝ)+1)*D*t)^k*
        ((k.factorial:ℝ)/(η/4)^k)*Real.exp (η/4)*actualOldNativeLiftGeom432 (η/2)
      (∀x:XuGap.ActualFiniteSU2OverlapU01.Site N.val,∀a:Fibre,
        ∑y:XuGap.ActualFiniteSU2OverlapU01.Site M.val×Fibre,
          ‖iteratedFDeriv ℝ k (fun v:ActualFrameInput N.val=>
            registeredOrdinaryMf S step row (actualOldPhysicalInsertedField432 V (t•v))
              R x y.1 a.1 y.2.1 a.2 y.2.2) 0‖*
            Real.exp (ρ*(nativeSupDist (nativeCenteredParent (m:=M.val) step.L x) (toNativeSite y.1):ℝ))≤36*P)∧
      (∀y:XuGap.ActualFiniteSU2OverlapU01.Site M.val,∀b:Fibre,
        ∑x:XuGap.ActualFiniteSU2OverlapU01.Site N.val×Fibre,
          ‖iteratedFDeriv ℝ k (fun v:ActualFrameInput N.val=>
            registeredOrdinaryMf S step row (actualOldPhysicalInsertedField432 V (t•v))
              R x.1 y x.2.1 b.1 x.2.2 b.2) 0‖*
            Real.exp (ρ*(nativeSupDist (nativeCenteredParent (m:=M.val) step.L x.1) (toNativeSite y):ℝ))≤
          (36*(step.L:ℝ)^4)*P):=by
  obtain ⟨C,D,hC,hD,hpath⟩:=actualOldNativeGaugeTransportScaledJet432 K
  refine ⟨C,D,hC,hD,?_⟩
  intro N M _ _ S step row V R k t η ρ Kc hNM hk ht hη hρ hρ' hKc hc
  let len:=fun z:LiftVector=>(actualOrdinaryEllCoverLength432 z:ℝ)
  let Dm:=3*(2*(step.L:ℝ)+1)*D*t
  let K0:=Kc/(step.L:ℝ)^2
  let H:=fun z:LiftVector=>K0*Real.exp (-η*len z)
  let J:=fun z:LiftVector=>C*Dm^k*(1+len z)^k
  let B0:=K0*C*Dm^k*((k.factorial:ℝ)/(η/4)^k)*Real.exp (η/4)
  let Q:=fun z:LiftVector=>H z*J z*Real.exp (ρ*len z)
  have h0(z:LiftVector):0≤H z:=by unfold H K0;positivity
  have hJ(z:LiftVector):0≤J z:=by unfold J Dm len;positivity
  have hQ(z:LiftVector):0≤Q z:=by unfold Q;positivity
  have hprice(z:LiftVector):Q z≤B0*Real.exp (-(η/2)*len z):=by
    have hp:=actualOldNativeContourWeightedMoment432 η ρ (len z) hη hρ' (by unfold len;positivity) k
    have hcap:=mul_le_mul_of_nonneg_left hp (by unfold K0 Dm;positivity:0≤K0*C*Dm^k)
    calc
      Q z=K0*C*Dm^k*((1+len z)^k*Real.exp (ρ*len z)*Real.exp (-η*len z)):=by unfold Q H J;ring
      _≤K0*C*Dm^k*((k.factorial:ℝ)/(η/4)^k*Real.exp (η/4)*Real.exp (-(η/2)*len z)):=hcap
      _=B0*Real.exp (-(η/2)*len z):=by unfold B0;ring
  have hsum:Summable (fun z:LiftVector=>B0*Real.exp (-(η/2)*len z)):=
    actualOldNativeExponentialLiftSummable432 (η/2) B0 (by positivity)
  have hS:Summable Q:=Summable.of_nonneg_of_le hQ hprice hsum
  have hH:Summable (fun z=>H z*J z):=Summable.of_nonneg_of_le (fun z=>mul_nonneg (h0 z) (hJ z))
    (fun z=>by
      unfold Q
      exact le_mul_of_one_le_right (mul_nonneg (h0 z) (hJ z))
        (Real.one_le_exp (mul_nonneg hρ (by unfold len;positivity)))) hS
  let U:=fun v:ActualFrameInput N.val=>actualOldPhysicalInsertedField432 V (t•v)
  let p:=fun x:XuGap.ActualFiniteSU2OverlapU01.Site N.val=>fun z:LiftVector=>canonicalRoute (registeredMixedDisplacement step.L
    (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)) z)
  have hP(x:XuGap.ActualFiniteSU2OverlapU01.Site N.val)(z:LiftVector)(ca cb:Fin 3):
      ContDiffAt ℝ k (fun v=>gaugeTransportEntry (U v) x (p x z) ca cb) 0:=
    ((hpath N.val V x (p x z) ca cb t ht).1.of_le (by simp)).contDiffAt
  have hJp(x:XuGap.ActualFiniteSU2OverlapU01.Site N.val)(z:LiftVector)(ca cb:Fin 3):
      ‖iteratedFDeriv ℝ k (fun v=>gaugeTransportEntry (U v) x (p x z) ca cb) 0‖≤J z:=by
    have h:=(hpath N.val V x (p x z) ca cb t ht).2 k hk
    have hlen:((p x z).length:ℝ)≤(step.L:ℝ)*len z+2*step.L:=
      actualOldNativeMixedRouteLength432 step (registeredResidue step.L step.hL x) z
    have hp:((p x z).length:ℝ)+1≤(2*(step.L:ℝ)+1)*(1+len z):=by
      unfold len at *
      nlinarith [Nat.cast_nonneg (α:=ℝ) step.L,Nat.cast_nonneg (α:=ℝ) (actualOrdinaryEllCoverLength432 z)]
    have h' :3*(((p x z).length:ℝ)+1)*D*t≤Dm*(1+len z):=by
      unfold Dm
      nlinarith [mul_le_mul_of_nonneg_right hp (show 0≤3*D*t by positivity)]
    refine h.trans ?_
    calc
      _≤C*(Dm*(1+len z))^k:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h' _) (by linarith)
      _=J z:=by unfold J;rw [mul_pow];ring
  have hur:=actualOldNativeMixedContourJetWeightedRows432 S step row U 0 R k ρ hNM hρ
    H J hH h0 hJ hS (fun x z a b=>hc (registeredResidue step.L step.hL x) z a b) hP hJp
  have hmass:(∑'z:LiftVector,Q z)≤B0*actualOldNativeLiftGeom432 (η/2):=by
    refine (hS.tsum_le_tsum hprice hsum).trans_eq ?_
    exact actualOldNativeExpLiftMass432 (η/2) B0 (by positivity)
  dsimp only
  constructor
  · intro x a
    exact (hur.1 x a).trans (mul_le_mul_of_nonneg_left hmass (by positivity))
  · intro y b
    exact (hur.2 y b).trans (mul_le_mul_of_nonneg_left hmass (by positivity))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMixedContourScaledWeighted432
