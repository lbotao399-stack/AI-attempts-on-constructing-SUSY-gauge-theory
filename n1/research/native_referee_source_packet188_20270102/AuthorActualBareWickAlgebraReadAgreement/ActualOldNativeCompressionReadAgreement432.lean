import ActualOldNativePhysicalWickTransportAgreement432
import ActualOldNativeFirstAlignedPrimitivePaths432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativeSignedRootedPredictor851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}{agree:Read→Prop}
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _

def actualOldNativeCorrectorReadAgreement432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)(ζ:ℂ)
    (U V:Config n)(cut:NativeSite n)(rm:Link n→List Read)(a:ℝ)
    (h:∀e,(∀r∈rm e,agree r)→U e=V e):
    ActualCountablePathReadAgreement432
      (actualOldNativeCompressionCorrector432 W L hW hL hn ζ U cut rm a)
      (actualOldNativeCompressionCorrector432 W L hW hL hn ζ V cut rm a) agree where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl
  coefficient i j p hp:=by
    let x:=actualOldNativeCompressionFineSite432 L hL hn i
    let route:=canonicalRoute (actualOldNativeCompressionLift432 L hL i j p)
    have hr:=actualTransportReads U V x route (fun e he=>h e (fun r hr=>
      hp r (List.mem_flatMap.mpr ⟨e,he,hr⟩)))
    change (if _ then _ • actualOldNativeAdjointBlock432 (signedTransport U x route) else 0)=
      (if _ then _ • actualOldNativeAdjointBlock432 (signedTransport V x route) else 0)
    rw [hr] <;> rfl

def actualOldNativeBandProjectionReadAgreement432(F:LiftVector→Fin 4→Fin 4→ℂ)(U V:Config n)
    (cut:NativeSite n)(η K:ℝ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (h:∀e,(∀r∈rm e,agree r)→U e=V e):
    ActualCountablePathReadAgreement432
      (actualOldNativeBandProjection432 F U cut η K rm stride a)
      (actualOldNativeBandProjection432 F V cut η K rm stride a) agree:=
  let hA:=actualOldNativeBandTransportReadAgreement432 F U V cut rm stride a h
  let hE:=actualOldNativeBandErrorReadAgreement432 F U V cut η K rm stride a h
  (ActualCountablePathReadAgreement432.add (ActualCountablePathReadAgreement432.refl _)
    (hA.mul (ActualCountablePathReadAgreement432.series actualOldNativeBandBinomialCoefficient432 (hE.pow)))).scale (1/2)

def actualOldNativeCompressionResidualReadAgreement432
    {A B:ActualOldNativeCompressionRawFlatPaths432 (ActualOldNativeSpinCompression432 n m) Read}
    (hRaw:ActualCountablePathReadAgreement432 A.raw B.raw agree)
    (hFlat:∀i j p,A.flat.coeff i j (A.shape i j p)=
      B.flat.coeff i j (B.shape i j (hRaw.shape i j p)))
    (L:ℕ)(hL:0<L)(hn:n=L*m)(U V:Config n)(rm:Link n→List Read)(a:ℝ)
    (h:∀e,(∀r∈rm e,agree r)→U e=V e):
    ActualCountablePathReadAgreement432
      (actualOldNativeCompressionGroupedResidual432 A L hL hn U rm a)
      (actualOldNativeCompressionGroupedResidual432 B L hL hn V rm a) agree where
  shape:=hRaw.shape
  sameLift:=hRaw.sameLift
  sameReads i j p:=by
    change A.raw.reads i j p++(actualRouteReads _ (canonicalRoute (A.raw.lift i j p))).flatMap rm=
      B.raw.reads i j (hRaw.shape i j p)++(actualRouteReads _ (canonicalRoute (B.raw.lift i j (hRaw.shape i j p)))).flatMap rm
    rw [hRaw.sameReads,hRaw.sameLift]
  sameWeight i j p:=by
    change A.raw.weight i j p*Real.exp (a*(canonicalRoute (A.raw.lift i j p)).length)=
      B.raw.weight i j (hRaw.shape i j p)*Real.exp (a*(canonicalRoute (B.raw.lift i j (hRaw.shape i j p))).length)
    rw [hRaw.sameWeight,hRaw.sameLift]
  coefficient i j p hp:=by
    let x:=actualOldNativeCompressionFineSite432 L hL hn i
    let route:=canonicalRoute (A.raw.lift i j p)
    have hr:=actualTransportReads U V x route (fun e he=>h e (fun r hr=>
      hp r (List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨e,he,hr⟩)))))
    have hc:=hRaw.coefficient i j p (fun r hr=>hp r (List.mem_append.mpr (Or.inl hr)))
    change A.flat.coeff i j (A.shape i j p)*actualOldNativeAdjointBlock432 (signedTransport U x route)-A.raw.coeff i j p=
      B.flat.coeff i j (B.shape i j (hRaw.shape i j p))*
        actualOldNativeAdjointBlock432 (signedTransport V x (canonicalRoute (B.raw.lift i j (hRaw.shape i j p))))-
        B.raw.coeff i j (hRaw.shape i j p)
    rw [←hRaw.sameLift,hFlat,hc,hr]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCorrectorReadAgreement432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandProjectionReadAgreement432
#print axioms Step17Source.Occupied.Marked.actualOldNativeCompressionResidualReadAgreement432
