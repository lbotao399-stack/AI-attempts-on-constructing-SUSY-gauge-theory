import ActualOldNativeSameCutWeightedRow432
import ActualOldRegisteredOrdinaryInputCoreUnified432
import ActualOldUniformEllCoverRetry432
import ActualOldNativeAllChannelDFAbsolute432

/-! Actual same registered fine ell coefficient, weighted full
row and column sum by its true original before-L analytic contour.
This is the literal ell in the all-channel affine producer. No
arbitrary row cap or changed physical law. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators Matrix
local instance (p:Prop):Decidable p:=Classical.propDecidable p
local notation "RawSite" => XuGap.ActualFiniteSU2OverlapU01.Site
variable {n m:ℕ}[NeZero n][NeZero m]{A B:Type}[Fintype A][Fintype B]

theorem actualOldNativeSameCutWeightedColumn432
    (F:FlatSymbol A B)(η K σ:ℝ)(hη:0<η)(hK:0≤K)(hσ:0≤σ)(hσmax:σ≤η/2)
    (hc:∀z a b,|actualPhysicalFourierCoefficient F z a b|≤
      K*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (U:Config n)(R:ℕ)(y:RawSite n)(b:B)(cb:Fin 3):
    ∑x:RawSite n×A×Fin 3,|actualCanonicalGaugeCoefficient F U R x.1 y x.2.1 b x.2.2 cb| *
      Real.exp (σ*(nativeSupDist (toNativeSite y) (toNativeSite x.1):ℝ))≤
      (3*(Fintype.card A:ℝ)*K)*actualOldNativeLiftGeom432 (η/2):=by
  let H:=actualOldNativeExpProfile432 (η/2) K
  have hH:Summable H:=actualOldNativeExponentialLiftSummable432 (η/2) K (by linarith)
  have h0:∀z,0≤H z:=fun z=>by dsimp [H,actualOldNativeExpProfile432];positivity
  calc
    _≤∑x:RawSite n×A×Fin 3,∑'z:LiftVector,if endSigned x.1 (canonicalRoute z)=y then H z else 0:=
      Finset.sum_le_sum (fun x _=>actualOldNativeSameCutWeightedEntry432 F η K σ hη hK hσ hσmax hc U R x.1 y x.2.1 b x.2.2 cb)
    _≤(Fintype.card (A×Fin 3):ℝ)*∑'z:LiftVector,H z:=
      actualOldNativeSameLevelColumnIndicatorMass432 y H hH h0
    _=_:=by
      rw [show H=fun z=>K*Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ)) from rfl,
        actualOldNativeExpLiftMass432 (η/2) K (by linarith)]
      simp [Fintype.card_prod] <;> ring

theorem actualOldNativeRegisteredOrdinaryEllWeightedBoth432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (step:ActualOrdinaryHistoryStep)(v:ActualPhysicalRowScalars)
    (U Ubar:Config n)(W Q:Config m)(R:ℕ)(σ:ℝ)(hσ:0≤σ)
    (hσm:σ≤actualOldHistUniformContourWidth432 J κmin row/4):
    let X:=registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step row v U Ubar W Q R
    let E:=(3*(Fintype.card HistTwo:ℝ)*actualOldHistUniformEllCap432 J κmin row)*
      actualOldNativeLiftGeom432 (actualOldHistUniformContourWidth432 J κmin row/4)
    0≤E ∧
    (∀a:RegisteredFace n×Fin 3,
      ∑b:RegisteredFace n×Fin 3,|X.ell a b| *
        Real.exp (σ*registeredFaceDistance a.1 b.1)≤E) ∧
    (∀b:RegisteredFace n×Fin 3,
      ∑a:RegisteredFace n×Fin 3,|X.ell a b| *
        Real.exp (σ*registeredFaceDistance a.1 b.1)≤E):=by
  intro X E
  let F:=restrictActualRealMomentum (actualEllSymbol (actualOldDiagonalHistory432 steps) row.σfine row.cdfine row.fineRoot)
  let η:=actualOldHistUniformContourWidth432 J κmin row/2
  let K:=actualOldHistUniformEllCap432 J κmin row
  obtain ⟨hw,hK,hc,_⟩:=actualOldUniformEllCover432 J steps hA hJ κmin hmin hκ row hRow
  have hη:0<η:=by unfold η; positivity
  have hσmax:σ≤η/2:=by dsimp [η];linarith
  have hF:∀z a b,|actualPhysicalFourierCoefficient F z a b|≤
      K*Real.exp (-η*((canonicalRoute z).length:ℝ)):=by
    intro z a b
    simpa only [F,K,η,actualOldLiteralEllCoeff432,actualOldNativeContourLengthEq432] using hc z a b
  have hηhalf:actualOldHistUniformContourWidth432 J κmin row / 2 / 2=actualOldHistUniformContourWidth432 J κmin row/4:=by ring
  have hE:0≤E:=by unfold E actualOldNativeLiftGeom432;positivity
  refine ⟨hE,?_,?_⟩
  · intro a
    have hh:=actualOldNativeSameCutWeightedRow432 F η K σ hη hK hσ hσmax hF U R a.1.1 a.1.2 a.2
    simpa [Fintype.sum_prod_type,X,registeredOrdinaryInput,registeredFaceDistance,F,E,K,η,hηhalf] using hh
  · intro b
    have hh:=actualOldNativeSameCutWeightedColumn432 F η K σ hη hK hσ hσmax hF U R b.1.1 b.1.2 b.2
    simpa [Fintype.sum_prod_type,X,registeredOrdinaryInput,registeredFaceDistance,F,E,K,η,hηhalf] using hh
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredOrdinaryEllWeightedBoth432
