import ActualOldNativeFreeCellCompression432
import ActualOldNativeHeldSameXRepair432
/-! Exact old one-grid free compression corrector and raw-minus-flat
grouped residual. The physical centered residue is native (x+(L−1)/2)
mod L; translated Paper coordinates have residue x mod L. Coarse
minus nodes use the true fine center. The full two-color matrices
are contracted before subtracting the flat expression, and AP occurs
only in the actual coefficient path, not a second canonical transport.
Actual row-price, summability and analytic inverse proof separate. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeSignedPathStokes948
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualRepairCompatiblePair851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeGroupedPathPrice851
open scoped BigOperators Matrix
open MeasureTheory Matrix
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _

def actualOldNativeCompressionCellIndex432 (L:ℕ)(hL:0<L)(i:(ActualOldNativeSpinCompression432 n m)):ActualOldNativeCellCompression432 L:=
  match i with
  | .inl f=>.inl ⟨(fun μ=>⟨((coord f.val.1 μ).val+(L-1)/2)%L,Nat.mod_lt _ hL⟩,f.val.2),f.property⟩
  | .inr g=>.inr ⟨g.val.2,g.property⟩

def actualOldNativeCompressionFineSite432 (L:ℕ)(hL:0<L)(hn:n=L*m)(i:(ActualOldNativeSpinCompression432 n m)):Site n:=
  match i with
  | .inl f=>f.val.1
  | .inr g=>fineCenter L hL hn g.val.1

def actualOldNativeCompressionOffset432(L:ℕ)(hL:0<L)(i:(ActualOldNativeSpinCompression432 n m)):LiftVector:=
  match actualOldNativeCompressionCellIndex432 L hL i with
  | .inl f=>actualOldNativeCellCentered432 L f.val.1
  | .inr _=>0

def actualOldNativeCompressionLift432(L:ℕ)(hL:0<L)(i j:(ActualOldNativeSpinCompression432 n m))(z:LiftVector):LiftVector:=
  fun μ=>(L:ℤ)*z μ+actualOldNativeCompressionOffset432 L hL j μ-
    actualOldNativeCompressionOffset432 L hL i μ

def actualOldNativeCellResolventFourier432(W L:ℕ)(hW:0<W)(hL:0<L)(ζ:ℂ)
    (z:LiftVector)(i j:ActualOldNativeCellCompression432 L):ℂ:=
  ((1/(2*Real.pi)^4:ℝ):ℂ)*
    ∫p in physicalMomentumBox,Complex.exp (-Complex.I*(dotLift p z:ℂ))*
      actualOldNativeCellCompressionResolvent432 W L hW hL ζ (fun μ=>(p μ:ℂ)) i j

def actualOldNativeCompressionCorrector432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
    (ζ:ℂ)(X:Config n)(cut:NativeSite n)(readMap:Link n→List Read)(a:ℝ):
    ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read where
  Path _ _:=LiftVector
  coeff i j z:=
    let x:=actualOldNativeCompressionFineSite432 L hL hn i
    let route:=canonicalRoute (actualOldNativeCompressionLift432 L hL i j z)
    if endSigned x route=actualOldNativeCompressionFineSite432 L hL hn j then
      (actualOldNativeCellResolventFourier432 W L hW hL ζ z
        (actualOldNativeCompressionCellIndex432 L hL i) (actualOldNativeCompressionCellIndex432 L hL j)*
      actualOldNativeCutReadPhase432 cut (actualRouteReads x route)) •
        actualOldNativeAdjointBlock432 (signedTransport X x route)
    else 0
  lift:=actualOldNativeCompressionLift432 L hL
  reads i j z:=(actualRouteReads (actualOldNativeCompressionFineSite432 L hL hn i)
    (canonicalRoute (actualOldNativeCompressionLift432 L hL i j z))).flatMap readMap
  weight i j z:=Real.exp (a*(canonicalRoute (actualOldNativeCompressionLift432 L hL i j z)).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

structure ActualOldNativeCompressionRawFlatPaths432 (I:Type)(Read:Type) where
  raw:ActualCountableColorPath I I Read
  flat:ActualCountableColorPath I I Read
  shape:∀i j,raw.Path i j≃flat.Path i j
  sameLift:∀i j p,raw.lift i j p=flat.lift i j (shape i j p)

def actualOldNativeCompressionGroupedResidual432
    (F:ActualOldNativeCompressionRawFlatPaths432 (ActualOldNativeSpinCompression432 n m) Read)(L:ℕ)(hL:0<L)(hn:n=L*m)
    (X:Config n)(readMap:Link n→List Read)(a:ℝ):ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read where
  Path:=F.raw.Path
  coeff i j p:=
    let route:=canonicalRoute (F.raw.lift i j p)
    F.flat.coeff i j (F.shape i j p)*
      actualOldNativeAdjointBlock432 (signedTransport X (actualOldNativeCompressionFineSite432 L hL hn i) route)-
      F.raw.coeff i j p
  lift:=F.raw.lift
  reads i j p:=F.raw.reads i j p++(actualRouteReads
    (actualOldNativeCompressionFineSite432 L hL hn i) (canonicalRoute (F.raw.lift i j p))).flatMap readMap
  weight i j p:=F.raw.weight i j p*Real.exp (a*(canonicalRoute (F.raw.lift i j p)).length)
  weight_nonneg i j p:=mul_nonneg (F.raw.weight_nonneg i j p) (Real.exp_pos _).le

def actualOldNativeCompressionProduct432
    (S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read)
    (P B:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read)
    (H:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read)
    (z ζ:ℂ)(A:ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read):ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read:=
  ((actualOldNativeColorGram432 S P B H z).add
    (ActualCountableColorPath.one.scale (-ζ))).mul A

def actualOldNativeCompressionCountableInverse432(A E:ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read):
    ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read:=
  ActualCountableColorPath.mul A (ActualCountableColorPath.series (fun _=>1) (ActualCountableColorPath.pow E))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompressionCorrector432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompressionGroupedResidual432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompressionCountableInverse432
