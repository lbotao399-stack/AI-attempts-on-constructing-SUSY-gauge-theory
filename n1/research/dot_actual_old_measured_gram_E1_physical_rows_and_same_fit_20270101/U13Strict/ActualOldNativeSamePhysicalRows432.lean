import ActualOldNativePhysicalEndpointMass432
import ActualOldNativePhysicalAbsEntry432

/-! Direct actual row/column sums of each true registered block.
All scalar coefficients are the original contour banks; weak short
path hypotheses use the same copied or held field at each actual site. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
local instance (p:Prop):Decidable p:=Classical.propDecidable p

def actualOldNativeExpProfile432(η K:ℝ)(z:LiftVector):ℝ:=
  K*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))

def actualOldWeakSameCap432(η K δ:ℝ)(r:ℕ):ℝ:=
  2*K*(δ*(2/η)+Real.exp (-(η/2)*(r:ℝ)))*actualOldNativeLiftGeom432 (η/2)

def actualOldWeakMixedCap432(η K δ:ℝ)(L r:ℕ):ℝ:=
  2*(K/(L:ℝ)^2)*(δ*(2*(L:ℝ)/η+2*L)+Real.exp (-(η/2)*((r:ℝ)-2*L)/L))*
    actualOldNativeLiftGeom432 (η/2)

theorem actualOldNativeContourLengthEq432(z:LiftVector):
    (canonicalRoute z).length=actualOrdinaryEllCoverLength432 z:=by
  rw [canonicalRoute_length];rfl

def actualOldPhysicalSameRowWeak432{n:ℕ}[NeZero n](U:Config n)(r:ℕ)(δ:ℝ)(x:Site n):Prop:=
  ∀z:LiftVector,(canonicalRoute z).length≤r→
    ∀e∈actualRouteReads x (canonicalRoute z),chord (U e)≤δ

def actualOldPhysicalSameColWeak432{n:ℕ}[NeZero n](U:Config n)(r:ℕ)(δ:ℝ)(y:Site n):Prop:=
  ∀x:Site n,∀z:LiftVector,(canonicalRoute z).length≤r→endSigned x (canonicalRoute z)=y→
    ∀e∈actualRouteReads x (canonicalRoute z),chord (U e)≤δ

section Same
variable {n:ℕ}[NeZero n]{A B:Type}[Fintype A][Fintype B]
variable (F:FlatSymbol A B)(η K:ℝ)(hη:0<η)(hK:0≤K)
variable (hc:∀z a b,|actualPhysicalFourierCoefficient F z a b|≤
      K*Real.exp (-η*((canonicalRoute z).length:ℝ)))
variable (U:Config n)(R:ℕ)
include hη hK hc

theorem actualOldNativeSameCutColumnCap432(y:Site n)(b:B)(cb:Fin 3):
    ∑x:Site n×A×Fin 3,|actualCanonicalGaugeCoefficient F U R x.1 y x.2.1 b x.2.2 cb|≤
    (3*(Fintype.card A:ℝ)*K)*actualOldNativeLiftGeom432 η:=by
  let H:=actualOldNativeExpProfile432 η K
  have hH:Summable H:=actualOldNativeExponentialLiftSummable432 η K hη
  have h0:∀z,0≤H z:=fun z=>by dsimp [H,actualOldNativeExpProfile432];positivity
  calc
    _≤∑x:Site n×A×Fin 3,∑'z:LiftVector,if endSigned x.1 (canonicalRoute z)=y then H z else 0:=
      Finset.sum_le_sum (fun x _=>actualOldNativeSameCutAbsEntry432 F U R x.1 y x.2.1 b x.2.2 cb H hH h0
        (fun z=>by simpa [H,actualOldNativeExpProfile432,actualOldNativeContourLengthEq432] using hc z x.2.1 b))
    _≤(Fintype.card (A×Fin 3):ℝ)*∑'z:LiftVector,H z:=
      actualOldNativeSameLevelColumnIndicatorMass432 y H hH h0
    _=_:=by rw [show H=fun z=>K*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)) from rfl,actualOldNativeExpLiftMass432 η K hη];simp [Fintype.card_prod];ring

theorem actualOldNativeSameFlatRowCap432(x:Site n)(a:A)(ca:Fin 3):
    ∑y:Site n×B×Fin 3,|actualOldUncutFlatCanonical432 F x y.1 a y.2.1 ca y.2.2|≤
    (3*(Fintype.card B:ℝ)*K)*actualOldNativeLiftGeom432 η:=by
  let H:=actualOldNativeExpProfile432 η K
  have hH:Summable H:=actualOldNativeExponentialLiftSummable432 η K hη
  have h0:∀z,0≤H z:=fun z=>by dsimp [H,actualOldNativeExpProfile432];positivity
  calc
    _≤∑y:Site n×B×Fin 3,∑'z:LiftVector,if endSigned x (canonicalRoute z)=y.1 then H z else 0:=
      Finset.sum_le_sum (fun y _=>actualOldNativeSameFlatAbsEntry432 F x y.1 a y.2.1 ca y.2.2 H hH h0
        (fun z=>by simpa [H,actualOldNativeExpProfile432,actualOldNativeContourLengthEq432] using hc z a y.2.1))
    _≤(Fintype.card (B×Fin 3):ℝ)*∑'z:LiftVector,H z:=
      actualOldNativeSameLevelRowIndicatorMass432 x H hH h0
    _=_:=by rw [show H=fun z=>K*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)) from rfl,actualOldNativeExpLiftMass432 η K hη];simp [Fintype.card_prod];ring

theorem actualOldNativeSameWeakRowCap432(r:ℕ)(hr:r≤R)(δ:ℝ)(hδ:0≤δ)
    (x:Site n)(a:A)(ca:Fin 3)(hWeak:actualOldPhysicalSameRowWeak432 U r δ x):
    ∑y:Site n×B×Fin 3,|actualCanonicalGaugeCoefficient F U R x y.1 a y.2.1 ca y.2.2-
      actualOldUncutFlatCanonical432 F x y.1 a y.2.1 ca y.2.2|≤
    3*(Fintype.card B:ℝ)*actualOldWeakSameCap432 η K δ r:=by
  let H:=actualOldNativeWeakProfile432 η K 1 0 δ r
  have hH:Summable H:=actualOldNativeWeakProfileSummable432 η K 1 0 δ r hη
  have h0:∀z,0≤H z:=fun z=>by dsimp [H,actualOldNativeWeakProfile432];positivity
  calc
    _≤∑y:Site n×B×Fin 3,∑'z:LiftVector,if endSigned x (canonicalRoute z)=y.1 then H z else 0:=
      Finset.sum_le_sum (fun y _=>actualOldNativeActualWeakSameEntry432 F U R r hr δ η K hδ hη hK
        x y.1 a y.2.1 ca y.2.2
        (fun z=>by simpa [actualOldNativeContourLengthEq432] using hc z a y.2.1)
        (fun z _ hz=>hWeak z hz))
    _≤(Fintype.card (B×Fin 3):ℝ)*∑'z:LiftVector,H z:=
      actualOldNativeSameLevelRowIndicatorMass432 x H hH h0
    _=_:=by
      rw [show H=actualOldNativeWeakProfile432 η K 1 0 δ r from rfl,actualOldNativeWeakProfileMass432 η K 1 0 δ r hη]
      simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,actualOldWeakSameCap432,one_mul,mul_zero,add_zero,div_one,mul_one,sub_zero]
      ring

theorem actualOldNativeSameWeakColCap432(r:ℕ)(hr:r≤R)(δ:ℝ)(hδ:0≤δ)
    (y:Site n)(b:B)(cb:Fin 3)(hWeak:actualOldPhysicalSameColWeak432 U r δ y):
    ∑x:Site n×A×Fin 3,|actualCanonicalGaugeCoefficient F U R x.1 y x.2.1 b x.2.2 cb-
      actualOldUncutFlatCanonical432 F x.1 y x.2.1 b x.2.2 cb|≤
    3*(Fintype.card A:ℝ)*actualOldWeakSameCap432 η K δ r:=by
  let H:=actualOldNativeWeakProfile432 η K 1 0 δ r
  have hH:Summable H:=actualOldNativeWeakProfileSummable432 η K 1 0 δ r hη
  have h0:∀z,0≤H z:=fun z=>by dsimp [H,actualOldNativeWeakProfile432];positivity
  calc
    _≤∑x:Site n×A×Fin 3,∑'z:LiftVector,if endSigned x.1 (canonicalRoute z)=y then H z else 0:=
      Finset.sum_le_sum (fun x _=>actualOldNativeActualWeakSameEntry432 F U R r hr δ η K hδ hη hK
        x.1 y x.2.1 b x.2.2 cb
        (fun z=>by simpa [actualOldNativeContourLengthEq432] using hc z x.2.1 b)
        (fun z hh hz=>hWeak x.1 z hz hh))
    _≤(Fintype.card (A×Fin 3):ℝ)*∑'z:LiftVector,H z:=
      actualOldNativeSameLevelColumnIndicatorMass432 y H hH h0
    _=_:=by 
      rw [show H=actualOldNativeWeakProfile432 η K 1 0 δ r from rfl,actualOldNativeWeakProfileMass432 η K 1 0 δ r hη]
      simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,actualOldWeakSameCap432,one_mul,mul_zero,add_zero,div_one,mul_one,sub_zero]
      ring

end Same
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameWeakRowCap432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSameWeakColCap432
