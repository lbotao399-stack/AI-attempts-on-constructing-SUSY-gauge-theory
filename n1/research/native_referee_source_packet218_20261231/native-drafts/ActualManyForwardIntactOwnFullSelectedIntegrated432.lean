import ActualFullSelectedVectorGuardedMagnitudeIntegrated432
import ActualManyForwardIntactOwnProfile432
import OriginalActualFullSelectedFlagReserveIntegrated851
import Mathlib.Tactic

/-! Actual same-law full selected signed Gaussian envelope, with a
measurable held physical packet magnitude tilted before the same joint
ratio/rare/score integral, retaining seed-count reserve. Original (11.5) actual raw owner
suppliers required ONLY when the full literal selected payload
is nonzero, including optional chart tests; never arbitrary unbounded Gaussian z. Source only. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open ActualGeneratedOwnerData851 ActualGeneratedOwnerModulus851 ActualGeneratedMandatorySplit851
 ActualWickPhysicalKey851 ActualWickGeneratedBase851 ActualRecordPathAssignments851
 ActualSixPhysicalRows851 ActualEnergyOccurrence851 ActualOwnerEnergyBinding851 ActualSeedOwnerCardinality851
 ActualSelectedEnergyRoster851 ActualInnerUnionReserve851 NativeSchwartz
 open MeasureTheory Matrix
open Step17Source.Occupied.HardTwo XuGap.ActualChosenSeedSector851
open scoped BigOperators ENNReal
noncomputable section
variable {Y Seed F B C K A H Fr De Tag Pr Z Out SK:Type}
 [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
 [Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
 [LinearOrder Out][Fintype Out][Fintype SK]
variable {n:ℕ}{O:Fin n→Type}[∀i,Fintype (O i)]{PT:(i:Fin n)→SK→Type}[∀i j,Fintype (PT i j)]

section Integrated
local instance (sites:Seed→Finset Y)(r:ℝ):DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _
variable {γ ι κ χ:Type}[Fintype γ][Fintype ι][DecidableEq ι][Fintype κ][Fintype χ]
variable (G1:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V1:ActualOwnerValues (Z:=ι→ℝ) (F:=F) (B:=B) (C:=C) (K:=K) (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (W1:ActualWickValues (Z:=ι→ℝ) (Out:=Out) (O:=O) (PT:=PT))

theorem actualManyForwardIntactOwnFullSelectedIntegrated
    (hr:0≤G1.r)(hdiam:∀l x,x∈G1.anchors l→∀y,y∈G1.anchors l→dist x y≤8*G1.r)
    (hfrozen:∀l∈G1.frozen,∃ s,G1.fsite l∈originalFullSeedHalo851 G1.sites G1.r s)
    {JMark:Type}[Fintype JMark][DecidableEq JMark]
    [DecidableEq B][DecidableEq Y]
    (N:ℕ+)(mark:JMark→ActualMixedStrengthMark N)
    (U:(ι→ℝ)→Paper.GaugeField (N*2))(tMark:ℝ)(htMark:0<tMark)(htMark1:tMark≤1)
    (Sf:Finset (Paper.Lattice (N*2)×Fin 4×Fin 4))(Sn:Finset B)(Bad:Finset Y)
    (hSeedCard:Fintype.card Seed=(actualChosenSeeds Sf Sn Bad).card)
    (hRoots:Function.Injective (fun h:JMark=>(mark h).x))
    (χProfile:ℝ→ℝ)(δ:ℝ)(hδ:0<δ)(hδ1:2*δ≤1)
    (hχ:∀ z,4≤z→χProfile z=0)
    (ratio:γ→(ι→ℝ)→ℂ)
    (F0:γ→(ι→ℝ)→ℝ)
    (hF0:∀g z,0≤F0 g z)
    (e:κ×χ↪ι)(R:ℝ)
    (Q C0:Matrix ι ι ℝ)(hQ:Q.PosDef)(β:ℂ)(hβ:0<β.re)
    (hratio:∀z,actualSelectedVectorLive G1 V1 W1 β ratio (fun z=>actualManyPhysicalStrengthScalar N mark tMark (U z)) e R z→∀g,‖ratio g z‖≤F0 g z)
    (hOwnLive:∀z,actualSelectedVectorLive G1 V1 W1 β ratio (fun z=>actualManyPhysicalStrengthScalar N mark tMark (U z)) e R z→∀j:JMark,
       (mark j).μ≠(mark j).ν→actualForwardOwnFace N (mark j)∉Sf→
       smallProfile χProfile (δ*tMark) (actualForwardOwnChord N (U z) (mark j))≠0)
    (c t μ lam:ℝ)(ht:0<t)(hc:0≤c)(hDelay:Real.log tMark⁻¹≤β.re*c*t^2/4)(hμ:0≤μ)(hlam:0≤lam)(hλ:lam≤β.re*μ*t/2)
    (packet:(ι→ℝ)→ℝ)(hmPacket:Measurable packet)
    (M:(ι→ℝ)→originalFullSeedComponent851 G1.sites G1.r→ℝ)(hM:∀z owner,0≤M z owner)
    (hN:∀owner,0<nativeOwnerCount G1.sites G1.r owner)
    (hPacket:∀z,actualSelectedVectorLive G1 V1 W1 β ratio (fun z=>actualManyPhysicalStrengthScalar N mark tMark (U z)) e R z→packet z≤∑ owner∈Finset.univ.image (originalFullSeedOwner851 G1.sites G1.r),M z owner)
    (hw:∀h,0≤G1.w h)(hsum:∑h,G1.w h=1)
    (hNoInner:∀owner h p,actualInnerUnionMask G1.sites G1.r owner (G1.affine h p)=true→G1.selected h p=false)
    (hOwnerNumerics:∀z,actualSelectedVectorLive G1 V1 W1 β ratio (fun z=>actualManyPhysicalStrengthScalar N mark tMark (U z)) e R z→∀(owner:originalFullSeedComponent851 G1.sites G1.r),
      GeneratedOwnerNumerics G1.sites G1.r owner G1.fine G1.noise G1.coarse G1.compl G1.affine
        (V1.rows z) G1.w G1.selected (V1.cur z) (V1.mean z) β G1.frozen G1.fsite (V1.sg z)
        G1.anchorsDe G1.anchorsTag G1.anchorsPr G1.kindPr (V1.detLog z) (V1.likelihood z) (V1.profile z) c t)
    (hMag:∀z,∀live:actualSelectedVectorLive G1 V1 W1 β ratio (fun z=>actualManyPhysicalStrengthScalar N mark tMark (U z)) e R z,∀owner,
      c*t^2*(nativeOwnerCount G1.sites G1.r owner:ℝ)+μ*t*M z owner≤
      (hOwnerNumerics z live owner).E-(hOwnerNumerics z live owner).L)
    (wo:(ι→ℝ)→∀i,O i→ℝ)(wp:(ι→ℝ)→∀i j,PT i j→ℝ)(s b scalarCap:ℝ)
    (hh:0<W1.h)(hb:0<b)(hs:0≤scalarCap)(hs0:0≤s)
    (ho:∀z,actualSelectedVectorLive G1 V1 W1 β ratio (fun z=>actualManyPhysicalStrengthScalar N mark tMark (U z)) e R z→∀i p,‖W1.openCoeff z i p‖≤wo z i p)
    (hp:∀z,actualSelectedVectorLive G1 V1 W1 β ratio (fun z=>actualManyPhysicalStrengthScalar N mark tMark (U z)) e R z→∀i j p,‖W1.pairCoeff z i j p‖≤wp z i j p)
    (hopen:∀z,actualSelectedVectorLive G1 V1 W1 β ratio (fun z=>actualManyPhysicalStrengthScalar N mark tMark (U z)) e R z→∀i,∑p,wo z i p≤s)
    (hpair:∀z,actualSelectedVectorLive G1 V1 W1 β ratio (fun z=>actualManyPhysicalStrengthScalar N mark tMark (U z)) e R z→∀i,∑j,∑p,wp z i j p≤b)
    (hscalar:∀z,actualSelectedVectorLive G1 V1 W1 β ratio (fun z=>actualManyPhysicalStrengthScalar N mark tMark (U z)) e R z→‖W1.scalar z‖≤scalarCap)
    {Kc Dc ac:ℝ}(hK:0<Kc)(hC:(β.re • Q)*C0=1)
    (hcap:(Kc • (1:Matrix ι ι ℝ)-C0).PosSemidef)(ha:0≤ac)(has:2*ac≤1/(2*Kc))
    (d:γ→ι→ℝ)(x:γ→ℝ)(hd:∀g i,0≤d g i)(hx:∀g,0≤x g)
    (hD:∀g,∑ i,d g i≤Dc)(hsmall:∀i,16*(∑g,d g i*x g)≤1/(2*Kc))
    (hmF:∀g,Measurable (F0 g))(hFbound:∀g z,F0 g z≤x g*Real.exp (2*x g*(1+∑i,d g i*(z i)^2)))
    
    (hf:∀out:Finset Out,Measurable (actualGeneratedSelectedPayload G1 V1 {W1 with out:=out} β ratio (fun z=>actualManyPhysicalStrengthScalar N mark tMark (U z)) e R)):
    let f:=fun z=>((Real.exp (lam*packet z)*(∑out:Finset Out,
      ‖actualGeneratedSelectedPayload G1 V1 {W1 with out:=out} β ratio (fun z=>actualManyPhysicalStrengthScalar N mark tMark (U z)) e R z‖):ℝ):ℂ)
    let B:= Real.exp (-(β.re*c*t^2/4)*(Fintype.card Seed:ℝ))*
        (scalarCap*(s+2*(Real.sqrt b/W1.h))^n)
    let price:=ENNReal.ofReal B*
        (ENNReal.ofReal ((∏ g,x g)^4*Real.exp ((8+16*Kc*Dc)*(∑ g,x g))))^(1/4:ℝ)*
        (ENNReal.ofReal (Real.exp ((2*ac*Kc*(Fintype.card χ:ℝ)-ac*R^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ)*
        (ENNReal.ofReal (Real.exp (3/4)))^(1/2:ℝ)
    (∫⁻ z,∑out:Finset Out,ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z*
      ((Real.exp (lam*packet z):ℂ)*ActualExteriorCoefficientRead851.actualOutputCoefficient out
        (actualGeneratedSelectedVector G1 V1 W1 β ratio (fun z=>actualManyPhysicalStrengthScalar N mark tMark (U z)) e R z))‖)≤
      ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card ι:ℝ)/2))*price ∧
      Integrable (fun z=>MagneticGrid.originalJoinedDensity944 Q β z*f z):=by
  classical
  intro f B price
  let m:=actualMarkedOwnSeedCount N mark Sf
  let CMark:ℝ:=(tMark⁻¹)^m
  have hCMark:0≤CMark:=by unfold CMark; positivity
  have hscore:∀ z,actualSelectedVectorLive G1 V1 W1 β ratio
      (fun z=>actualManyPhysicalStrengthScalar N mark tMark (U z)) e R z→
      ‖actualManyPhysicalStrengthScalar N mark tMark (U z)‖≤CMark:=by
    intro z live
    exact actualManyForwardIntactOwnPrice N mark Sf (U z) χProfile δ tMark hδ hδ1 htMark hχ (hOwnLive z live)
  let Bhalf:=Real.exp (-(β.re*c*t^2/2)*(Fintype.card Seed:ℝ))*
    (scalarCap*(s+2*(Real.sqrt b/W1.h))^n)
  have hSeedPay:Real.exp (-(β.re*c*t^2/2)*(Fintype.card Seed:ℝ))*CMark≤
      Real.exp (-(β.re*c*t^2/4)*(Fintype.card Seed:ℝ)):=by
    have hh:=actualMarkedOwnSeedReserve N mark Sf Sn Bad tMark (β.re*c*t^2/2) 1
      htMark htMark1 (by positivity) (by convert hDelay using 1 <;> ring) hRoots
    rw [←hSeedCard] at hh
    convert hh using 1 <;> unfold CMark m <;> ring
  have hBudget:Bhalf*CMark≤B:=by
    dsimp [Bhalf,B]
    rw [mul_assoc,mul_comm (scalarCap * _) CMark,←mul_assoc]
    exact mul_le_mul_of_nonneg_right hSeedPay (by positivity)
  have hBase:=actualFullSelectedVectorGuardedMagnitudeIntegrated G1 V1 W1 hr hdiam hfrozen
    ratio (fun z=>actualManyPhysicalStrengthScalar N mark tMark (U z)) F0 (fun _=>CMark) hF0 e R Q C0 hQ β hβ
    hratio hscore c t μ lam ht hμ hlam hλ packet hmPacket M hM hN hPacket hw hsum hNoInner hOwnerNumerics hMag
    wo wp s b scalarCap hh hb hs hs0 ho hp hopen hpair hscalar hK hC hcap ha has
    d x hd hx hD hsmall hmF hFbound 0 hCMark measurable_const (fun _=>by simp [hCMark]) hf
  dsimp only at hBase
  constructor
  · refine hBase.1.trans ?_
    apply mul_le_mul_left'
    -- The constant-score L² term contains CMark². Its square
    -- root is CMark once; commute the other two positive factors,
    -- then use the actual typed seed budget above.
    dsimp [price]
    simp only [Nat.mul_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one]
    rw [ENNReal.ofReal_mul (sq_nonneg CMark),ENNReal.mul_rpow_of_nonneg _ _ (by norm_num:0≤(1/2:ℝ)),
      ENNReal.ofReal_rpow_of_nonneg (sq_nonneg CMark) (by norm_num:0≤(1/2:ℝ)),
      ←Real.sqrt_eq_rpow,Real.sqrt_sq hCMark]
    -- Source-only: remaining associativity/monotonicity exact.
    calc
      _=ENNReal.ofReal (Bhalf*CMark)*
          (ENNReal.ofReal ((∏ g,x g)^4*Real.exp ((8+16*Kc*Dc)*(∑g,x g))))^(1/4:ℝ)*
          (ENNReal.ofReal (Real.exp ((2*ac*Kc*(Fintype.card χ:ℝ)-ac*R^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ)*
          (ENNReal.ofReal (Real.exp (3/4)))^(1/2:ℝ):=by
            rw [ENNReal.ofReal_mul (by positivity:0≤Bhalf)]
            ac_rfl
      _≤_:=by gcongr; exact ENNReal.ofReal_le_ofReal hBudget
  · exact hBase.2

end Integrated
end
end XuGap.ActualGeneratedComponentIntegrated851
