import ActualOldNativeSameCutRowCap432
import ActualOldNativeWeakPhysicalGeometry432

/-! Actual original matched same-level cut-row exponential weighted
absolute price for relaxed selector (10.7). The actual torus distance
of a stored endpoint is at most the true lifted path length, so the
weight exp(σ d) with 0≤σ≤η/2 retains a positive contour exponent.
No global weak field, cancellation of signed coefficients or volume
factor is needed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
local instance (p:Prop):Decidable p:=Classical.propDecidable p
variable {n:ℕ}[NeZero n]{A B:Type}[Fintype A][Fintype B]
local notation "RawSite" => XuGap.ActualFiniteSU2OverlapU01.Site

theorem actualOldNativeSameCutWeightedEntry432
    (F:FlatSymbol A B)(η K σ:ℝ)(hη:0<η)(hK:0≤K)(hσ:0≤σ)(hσmax:σ≤η/2)
    (hc:∀z a b,|actualPhysicalFourierCoefficient F z a b|≤
      K*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (U:Config n)(R:ℕ)(x y:RawSite n)(a:A)(b:B)(ca cb:Fin 3):
    |actualCanonicalGaugeCoefficient F U R x y a b ca cb| *
      Real.exp (σ*(nativeSupDist (toNativeSite y) (toNativeSite x):ℝ))≤
    ∑'z:LiftVector,if endSigned x (canonicalRoute z)=y then actualOldNativeExpProfile432 (η/2) K z else 0:=by
  let H:=actualOldNativeExpProfile432 η K
  let H2:=actualOldNativeExpProfile432 (η/2) K
  have hH:Summable H:=actualOldNativeExponentialLiftSummable432 η K hη
  have hH2:Summable H2:=actualOldNativeExponentialLiftSummable432 (η/2) K (by linarith)
  have h0:∀z,0≤H z:=fun z=>by dsimp [H,actualOldNativeExpProfile432];positivity
  have h02:∀z,0≤H2 z:=fun z=>by dsimp [H2,actualOldNativeExpProfile432];positivity
  let w:=Real.exp (σ*(nativeSupDist (toNativeSite y) (toNativeSite x):ℝ))
  have hw:0≤w:=(Real.exp_pos _).le
  let P:=fun z:LiftVector=>if endSigned x (canonicalRoute z)=y then H z else 0
  let P2:=fun z:LiftVector=>if endSigned x (canonicalRoute z)=y then H2 z else 0
  have hp:Summable P:=Summable.of_nonneg_of_le (fun z=>by dsimp [P];split;exact h0 _;exact le_rfl)
    (fun z=>by dsimp [P];split;exact le_rfl;exact h0 _) hH
  have hp2:Summable P2:=Summable.of_nonneg_of_le (fun z=>by dsimp [P2];split;exact h02 _;exact le_rfl)
    (fun z=>by dsimp [P2];split;exact le_rfl;exact h02 _) hH2
  have hdom:∀z:LiftVector,P z*w≤P2 z:=by
    intro z
    dsimp [P,P2]
    split
    next hz=>
      have hd:nativeSupDist (toNativeSite y) (toNativeSite x)≤(canonicalRoute z).length:=by
        rw [actualOldNativeWeakSupSymm432,←hz]
        exact actualOldNativeWeakEndpointRadius432 _ _
      have hd':(nativeSupDist (toNativeSite y) (toNativeSite x):ℝ)≤(actualOrdinaryEllCoverLength432 z:ℝ):=by
        rw [←actualOldNativeContourLengthEq432]
        exact_mod_cast hd
      dsimp [H,H2,w,actualOldNativeExpProfile432]
      rw [mul_assoc,←Real.exp_add]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK
      have hh:=mul_le_mul_of_nonneg_left hd' hσ
      nlinarith only [hh,mul_le_mul_of_nonneg_right hσmax (show 0≤(actualOrdinaryEllCoverLength432 z:ℝ) by positivity)]
    next hz=>simp [hz]
  have hentry:=actualOldNativeSameCutAbsEntry432 F U R x y a b ca cb H hH h0
    (fun z=>by simpa [H,actualOldNativeExpProfile432,actualOldNativeContourLengthEq432] using hc z a b)
  calc
    _≤(∑'z,P z)*w:=mul_le_mul_of_nonneg_right hentry hw
    _=∑'z,P z*w:=by rw [tsum_mul_right]
    _≤∑'z,P2 z:=(hp.mul_right w).tsum_le_tsum hdom hp2
    _=_:=rfl

theorem actualOldNativeSameCutWeightedRow432
    (F:FlatSymbol A B)(η K σ:ℝ)(hη:0<η)(hK:0≤K)(hσ:0≤σ)(hσmax:σ≤η/2)
    (hc:∀z a b,|actualPhysicalFourierCoefficient F z a b|≤
      K*Real.exp (-η*((canonicalRoute z).length:ℝ)))
    (U:Config n)(R:ℕ)(x:RawSite n)(a:A)(ca:Fin 3):
    ∑y:RawSite n×B×Fin 3,|actualCanonicalGaugeCoefficient F U R x y.1 a y.2.1 ca y.2.2| *
      Real.exp (σ*(nativeSupDist (toNativeSite y.1) (toNativeSite x):ℝ))≤
      (3*(Fintype.card B:ℝ)*K)*actualOldNativeLiftGeom432 (η/2):=by
  let H:=actualOldNativeExpProfile432 (η/2) K
  have hH:Summable H:=actualOldNativeExponentialLiftSummable432 (η/2) K (by linarith)
  have h0:∀z,0≤H z:=fun z=>by dsimp [H,actualOldNativeExpProfile432];positivity
  calc
    _≤∑y:RawSite n×B×Fin 3,∑'z:LiftVector,if endSigned x (canonicalRoute z)=y.1 then H z else 0:=
      Finset.sum_le_sum (fun y _=>actualOldNativeSameCutWeightedEntry432 F η K σ hη hK hσ hσmax hc U R x y.1 a y.2.1 ca y.2.2)
    _≤(Fintype.card (B×Fin 3):ℝ)*∑'z:LiftVector,H z:=actualOldNativeSameLevelRowIndicatorMass432 x H hH h0
    _=_:=by
      rw [show H=fun z=>K*Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ)) from rfl,
        actualOldNativeExpLiftMass432 (η/2) K (by linarith)]
      simp [Fintype.card_prod] <;> ring
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameCutWeightedEntry432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameCutWeightedRow432
