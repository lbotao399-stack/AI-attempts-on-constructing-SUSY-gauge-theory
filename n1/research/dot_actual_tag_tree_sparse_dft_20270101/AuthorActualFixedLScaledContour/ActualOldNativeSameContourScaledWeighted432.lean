import ActualOldNativeSamePhysicalRows432
import ActualOldNativeGaugeTransportScaledJet432
import ActualOldNativeSameContourJetWeightedRows432
import ActualOldNativeContourWeightedMoment432
/-! Actual same-level physical contour mixed jet in the t-scaled
true fine-link input, with exponential physical row and column price.
Actual lifted Fourier decay and genuine signed path jet are both
instantiated; half contour decay retained. No period in constants. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeFaceSelectorBall851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators ContDiff
local instance (p:Prop):Decidable p:=Classical.propDecidable p

theorem actualOldNativeSameContourScaledWeighted432(K:ℕ):
    ∃C D:ℝ,1≤C∧1≤D∧∀(n:ℕ)[NeZero n],
      ∀(A B:Type)[Fintype A][Fintype B],
      ∀(T:FlatSymbol A B)(V:Config n)(R k:ℕ)(t η ρ Kc:ℝ),
      k≤K→0<t→0<η→0≤ρ→ρ≤η/4→0≤Kc→
      (∀z a b,|actualPhysicalFourierCoefficient T z a b|≤
        Kc*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))→
      let P:=Kc*C*(3*D*t)^k*((k.factorial:ℝ)/(η/4)^k)*Real.exp (η/4)*
        actualOldNativeLiftGeom432 (η/2)
      (∀x:XuGap.ActualFiniteSU2OverlapU01.Site n,∀a:A,∀ca:Fin 3,
        ∑y:XuGap.ActualFiniteSU2OverlapU01.Site n×B×Fin 3,
          ‖iteratedFDeriv ℝ k (fun v:ActualFrameInput n=>
            actualCanonicalGaugeCoefficient T (actualOldPhysicalInsertedField432 V (t•v))
              R x y.1 a y.2.1 ca y.2.2) 0‖*
            Real.exp (ρ*(nativeSupDist (toNativeSite x) (toNativeSite y.1):ℝ))≤
          (Fintype.card (B×Fin 3):ℝ)*P)∧
      (∀y:XuGap.ActualFiniteSU2OverlapU01.Site n,∀b:B,∀cb:Fin 3,
        ∑x:XuGap.ActualFiniteSU2OverlapU01.Site n×A×Fin 3,
          ‖iteratedFDeriv ℝ k (fun v:ActualFrameInput n=>
            actualCanonicalGaugeCoefficient T (actualOldPhysicalInsertedField432 V (t•v))
              R x.1 y x.2.1 b x.2.2 cb) 0‖*
            Real.exp (ρ*(nativeSupDist (toNativeSite x.1) (toNativeSite y):ℝ))≤
          (Fintype.card (A×Fin 3):ℝ)*P):=by
  obtain ⟨C,D,hC,hD,hpath⟩:=actualOldNativeGaugeTransportScaledJet432 K
  refine ⟨C,D,hC,hD,?_⟩
  intro n _ A B _ _ T V R k t η ρ Kc hk ht hη hρ hρ' hKc hc
  let len:=fun z:LiftVector=>(actualOrdinaryEllCoverLength432 z:ℝ)
  let H:=fun z:LiftVector=>Kc*Real.exp (-η*len z)
  let J:=fun z:LiftVector=>C*(3*D*t)^k*(1+len z)^k
  let B0:=Kc*C*(3*D*t)^k*((k.factorial:ℝ)/(η/4)^k)*Real.exp (η/4)
  let Q:=fun z:LiftVector=>H z*J z*Real.exp (ρ*len z)
  have h0(z:LiftVector):0≤H z:=by unfold H;positivity
  have hJ(z:LiftVector):0≤J z:=by unfold J len;positivity
  have hQ(z:LiftVector):0≤Q z:=by unfold Q;positivity
  have hprice(z:LiftVector):Q z≤B0*Real.exp (-(η/2)*len z):=by
    have hp:=actualOldNativeContourWeightedMoment432 η ρ (len z) hη hρ' (by unfold len;positivity) k
    have hcap:=mul_le_mul_of_nonneg_left hp (by positivity:0≤Kc*C*(3*D*t)^k)
    calc
      Q z=Kc*C*(3*D*t)^k*((1+len z)^k*Real.exp (ρ*len z)*Real.exp (-η*len z)):=by unfold Q H J;ring
      _≤Kc*C*(3*D*t)^k*((k.factorial:ℝ)/(η/4)^k*Real.exp (η/4)*Real.exp (-(η/2)*len z)):=hcap
      _=B0*Real.exp (-(η/2)*len z):=by unfold B0;ring
  have hsum:Summable (fun z:LiftVector=>B0*Real.exp (-(η/2)*len z)):=
    actualOldNativeExponentialLiftSummable432 (η/2) B0 (by positivity)
  have hS:Summable Q:=Summable.of_nonneg_of_le hQ hprice hsum
  have hH:Summable (fun z=>H z*J z):=Summable.of_nonneg_of_le (fun z=>mul_nonneg (h0 z) (hJ z))
    (fun z=>by
      unfold Q
      exact le_mul_of_one_le_right (mul_nonneg (h0 z) (hJ z))
        (Real.one_le_exp (mul_nonneg hρ (by unfold len;positivity)))) hS
  let U:=fun v:ActualFrameInput n=>actualOldPhysicalInsertedField432 V (t•v)
  have hP(x:XuGap.ActualFiniteSU2OverlapU01.Site n)(z:LiftVector)(ca cb:Fin 3):
      ContDiffAt ℝ k (fun v=>gaugeTransportEntry (U v) x (canonicalRoute z) ca cb) 0:=
    ((hpath n V x (canonicalRoute z) ca cb t ht).1.of_le (by simp)).contDiffAt
  have hJp(x:XuGap.ActualFiniteSU2OverlapU01.Site n)(z:LiftVector)(ca cb:Fin 3):
      ‖iteratedFDeriv ℝ k (fun v=>gaugeTransportEntry (U v) x (canonicalRoute z) ca cb) 0‖≤J z:=by
    have h:=(hpath n V x (canonicalRoute z) ca cb t ht).2 k hk
    rw [actualOldNativeContourLengthEq432] at h
    have heq:(3*((actualOrdinaryEllCoverLength432 z:ℝ)+1)*D*t)^k=
      (3*D*t)^k*(1+(actualOrdinaryEllCoverLength432 z:ℝ))^k:=by
      rw [←mul_pow]
      congr 1
      ring
    rw [heq] at h
    simpa [J,len,mul_assoc] using h
  have hur:=actualOldNativeSameContourJetWeightedRows432 T U 0 R k ρ hρ H J hH h0 hJ hS hc hP hJp
  have hmass:(∑'z:LiftVector,Q z)≤B0*actualOldNativeLiftGeom432 (η/2):=by
    refine (hS.tsum_le_tsum hprice hsum).trans_eq ?_
    exact actualOldNativeExpLiftMass432 (η/2) B0 (by positivity)
  dsimp only
  constructor
  · intro x a ca
    exact (hur.1 x a ca).trans (mul_le_mul_of_nonneg_left hmass (by positivity))
  · intro y b cb
    exact (hur.2 y b cb).trans (mul_le_mul_of_nonneg_left hmass (by positivity))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameContourScaledWeighted432
