import ActualOldNativeFirstPathShapes432
/-! Original exact first sharp open-end path bank. Subtract full flat
factorized product at its physical lift before taking abs, then add the
same original free cell end Fourier path once. Separate P1 unaffected.
No assertion of sharp row norm without actual uniform estimates. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeSignedPathStokes948
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
open Matrix MeasureTheory
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]{Read:Type}

def actualOldNativeCellCoarseBand432(W L:ℕ)(hW:0<W)(hL:0<L)(p:HistMomentum):Matrix (Fin 4) (Fin 4) ℂ:=
  actualOldNativeRegularBandProjection432 (L*W) (Nat.mul_pos hL hW) .smooth p

def actualOldNativeCellKrow432(W L:ℕ)(hW:0<W)(hL:0<L)(p:HistMomentum):
    Matrix (ActualOldNativeCellSpin432 L) (ActualOldNativeCellCompression432 L) ℂ:=
  actualOldNativeCellFineBand432 W L hW .smooth p*(actualOldNativeCellAF432 L (-p))ᵀ*
    actualOldNativeCellCompressionResolvent432 W L hW hL 0 p

def actualOldNativeCellTrow432(W L:ℕ)(hW:0<W)(hL:0<L)(p:HistMomentum):
    Matrix (Fin 4) (ActualOldNativeCellCompression432 L) ℂ:=
  (1-actualOldNativeCellCoarseBand432 W L hW hL p)*(actualOldNativeCellAG432 L (-p))ᵀ*
    actualOldNativeCellCompressionResolvent432 W L hW hL 0 p

def actualOldNativeCellParticleEndSymbol432(W L:ℕ)(hW:0<W)(hL:0<L)(p:HistMomentum):
    Matrix (Fin 4) (ActualOldNativeCellSpin432 L) ℂ:=
  actualOldNativeCellTrow432 W L hW hL p*actualOldNativeCellAF432 L p

def actualOldNativeCellHoleEndSymbol432(W L:ℕ)(hW:0<W)(hL:0<L)(p:HistMomentum):
    Matrix (ActualOldNativeCellSpin432 L) (Fin 4) ℂ:=
  actualOldNativeCellKrow432 W L hW hL p*actualOldNativeCellAG432 L p*actualOldNativeCellCoarseBand432 W L hW hL p

def actualOldNativeFineCellIndex432(L:ℕ)(hL:0<L)(x:(ActualOldNativeSpinSite432 n)):ActualOldNativeCellSpin432 L:=
  (fun i=>⟨((coord x.1 i).val+(L-1)/2)%L,Nat.mod_lt _ hL⟩,x.2)

def actualOldNativeFreeEndLift432(L:ℕ)(hL:0<L)(x:(ActualOldNativeSpinSite432 n))(d:LiftVector)(particle:Bool):LiftVector:=
  fun i=>(L:ℤ)*d i+(if particle then 1 else -1)*actualOldNativeCellCentered432 L (actualOldNativeFineCellIndex432 L hL x).1 i

def actualOldNativeFreeEndFourier432 {I J:Type}(F:HistMomentum→Matrix I J ℂ)(d:LiftVector)(i:I)(j:J):ℂ:=
  ((1/(2*Real.pi)^4:ℝ):ℂ)*
    ∫p in physicalMomentumBox,Complex.exp (-Complex.I*(dotLift p d:ℂ))*F (fun μ=>(p μ:ℂ)) i j

def actualOldNativeFreeParticleEndBank432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
    (X:Config n)(cut:NativeSite n)(readF:Link n→List Read)(a:ℝ):ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 n) Read where
  Path _ _:=LiftVector
  coeff i j d:=
    let x:=fineCenter L hL hn i.1
    let route:=canonicalRoute (actualOldNativeFreeEndLift432 L hL j d true)
    if endSigned x route=j.1 then
      (actualOldNativeFreeEndFourier432 (actualOldNativeCellParticleEndSymbol432 W L hW hL) d i.2
        (actualOldNativeFineCellIndex432 L hL j)*actualOldNativeCutReadPhase432 cut (actualRouteReads x route)) •
      actualOldNativeAdjointBlock432 (signedTransport X x route)
    else 0
  lift _ j d:=actualOldNativeFreeEndLift432 L hL j d true
  reads i j d:=(actualRouteReads (fineCenter L hL hn i.1)
    (canonicalRoute (actualOldNativeFreeEndLift432 L hL j d true))).flatMap readF
  weight _ j d:=Real.exp (a*(canonicalRoute (actualOldNativeFreeEndLift432 L hL j d true)).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

def actualOldNativeFreeHoleEndBank432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
    (X:Config n)(cut:NativeSite n)(readF:Link n→List Read)(a:ℝ):ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read where
  Path _ _:=LiftVector
  coeff i j d:=
    let route:=canonicalRoute (actualOldNativeFreeEndLift432 L hL i d false)
    if endSigned i.1 route=fineCenter L hL hn j.1 then
      (actualOldNativeFreeEndFourier432 (actualOldNativeCellHoleEndSymbol432 W L hW hL) d
        (actualOldNativeFineCellIndex432 L hL i) j.2*actualOldNativeCutReadPhase432 cut (actualRouteReads i.1 route)) •
      actualOldNativeAdjointBlock432 (signedTransport X i.1 route)
    else 0
  lift i _ d:=actualOldNativeFreeEndLift432 L hL i d false
  reads i _ d:=(actualRouteReads i.1 (canonicalRoute (actualOldNativeFreeEndLift432 L hL i d false))).flatMap readF
  weight i _ d:=Real.exp (a*(canonicalRoute (actualOldNativeFreeEndLift432 L hL i d false)).length)
  weight_nonneg _ _ _:=(Real.exp_pos _).le

def actualOldNativeGroupedEndDifference432 {I J:Type}
    (raw flat:ActualCountableColorPath I J Read)(shape:∀i j,raw.Path i j≃flat.Path i j)
    (site:I→Site n)(X:Config n)(readF:Link n→List Read)(a:ℝ):ActualCountableColorPath I J Read where
  Path:=raw.Path
  coeff i j p:=raw.coeff i j p-flat.coeff i j (shape i j p)*
    actualOldNativeAdjointBlock432 (signedTransport X (site i) (canonicalRoute (raw.lift i j p)))
  lift:=raw.lift
  reads i j p:=raw.reads i j p++(actualRouteReads (site i) (canonicalRoute (raw.lift i j p))).flatMap readF
  weight i j p:=raw.weight i j p*Real.exp (a*(canonicalRoute (raw.lift i j p)).length)
  weight_nonneg i j p:=mul_nonneg (raw.weight_nonneg i j p) (Real.exp_pos _).le

def actualOldNativeGroupedEndShape432 {I J:Type}
    {raw raw' flat flat':ActualCountableColorPath I J Read}
    (h:ActualOldNativeFixedCountableShape432 raw raw')
    (s:∀i j,raw.Path i j≃flat.Path i j)(s':∀i j,raw'.Path i j≃flat'.Path i j)
    (site:I→Site n)(U V:Config n)(readF:Link n→List Read)(a:ℝ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeGroupedEndDifference432 raw flat s site U readF a)
      (actualOldNativeGroupedEndDifference432 raw' flat' s' site V readF a) where
  shape:=h.shape
  sameLift:=h.sameLift
  sameReads i j p:=by
    change raw.reads i j p++(actualRouteReads (site i) (canonicalRoute (raw.lift i j p))).flatMap readF=
      raw'.reads i j (h.shape i j p)++(actualRouteReads (site i) (canonicalRoute (raw'.lift i j (h.shape i j p)))).flatMap readF
    rw [h.sameReads,h.sameLift]
  sameWeight i j p:=by
    change raw.weight i j p*Real.exp (a*(canonicalRoute (raw.lift i j p)).length)=
      raw'.weight i j (h.shape i j p)*Real.exp (a*(canonicalRoute (raw'.lift i j (h.shape i j p))).length)
    rw [h.sameWeight,h.sameLift]

def actualOldNativeFreeParticleShape432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
    (U V:Config n)(cut:NativeSite n)(readMap:Link n→List Read)(a:ℝ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeFreeParticleEndBank432 W L hW hL hn U cut readMap a)
      (actualOldNativeFreeParticleEndBank432 W L hW hL hn V cut readMap a) where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl

def actualOldNativeFreeHoleShape432(W L:ℕ)(hW:0<W)(hL:0<L)(hn:n=L*m)
    (U V:Config n)(cut:NativeSite n)(readMap:Link n→List Read)(a:ℝ):
    ActualOldNativeFixedCountableShape432 (actualOldNativeFreeHoleEndBank432 W L hW hL hn U cut readMap a)
      (actualOldNativeFreeHoleEndBank432 W L hW hL hn V cut readMap a) where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFreeParticleEndBank432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFreeHoleEndBank432
#print axioms Step17Source.Occupied.Marked.actualOldNativeGroupedEndShape432
