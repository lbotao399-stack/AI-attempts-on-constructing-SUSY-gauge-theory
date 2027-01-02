import ActualOldOrdinaryOriginalRatePairLeaves432
/-! Exact original mixed AF/AG, stationary B, Gram and product
with reference corrector, lifting the same original path
constructors through the verified rate/support pairing. This
is not a new physical inverse or normalized law. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators
set_option maxHeartbeats 1700000
attribute [local instance] Classical.propDecidable
variable {N M:ℕ}[NeZero N][NeZero M]{Read:Type}

abbrev ActualOldOrdinaryOriginalSRatePair432(N M L:ℕ)(Read:Type):=
  ActualOldOrdinaryOriginalRatePair432
    (fun x:ActualOldOrdinaryOriginalNativeSpin432 N=>x.1)
    (fun y:ActualOldOrdinaryOriginalNativeSpin432 M=>actualOldOrdinaryOriginalSmoothRoot432 N M L y.1) Read
abbrev ActualOldOrdinaryOriginalPRatePair432(N:ℕ)(Read:Type):=
  ActualOldOrdinaryOriginalRatePair432
    (fun x:ActualOldOrdinaryOriginalNativeSpin432 N=>x.1)
    (fun y:ActualOldOrdinaryOriginalNativeSpin432 N=>y.1) Read
abbrev ActualOldOrdinaryOriginalHRatePair432(N M L:ℕ)(Read:Type):=
  ActualOldOrdinaryOriginalRatePair432
    (fun x:ActualOldOrdinaryOriginalNativeSpin432 M=>actualOldOrdinaryOriginalSmoothRoot432 N M L x.1)
    (fun y:ActualOldOrdinaryOriginalNativeSpin432 M=>actualOldOrdinaryOriginalSmoothRoot432 N M L y.1) Read
abbrev ActualOldOrdinaryOriginalARatePair432(N M L:ℕ)(Read:Type):=
  ActualOldOrdinaryOriginalRatePair432 (actualOldOrdinaryOriginalContourFineSite432 N M L)
    (actualOldOrdinaryOriginalContourFineSite432 N M L) Read

def actualOldOrdinaryOriginalAFRatePair432(L:ℕ)(S:ActualOldOrdinaryOriginalSRatePair432 N M L Read)(z:ℂ):
    ActualOldOrdinaryOriginalRatePair432 (actualOldOrdinaryOriginalContourFineSite432 N M L)
      (fun y:ActualOldOrdinaryOriginalNativeSpin432 N=>y.1) Read where
  raw a:=actualOldOrdinaryOriginalColorAF432 (S.raw a) z
  flat a:=actualOldOrdinaryOriginalColorAF432 (S.flat a) 0
  shape a:=actualOldOrdinaryOriginalColorAFShape432 (S.shape a) z 0
  rawReserve a ha:=actualOldOrdinaryOriginalAFReserve432 (S.rawReserve a ha) z
  flatReserve a ha:=actualOldOrdinaryOriginalAFReserve432 (S.flatReserve a ha) 0
  rawEnd a:=actualOldOrdinaryOriginalAFEndpoint432 _ L z (S.rawEnd a)
  flatEnd a:=actualOldOrdinaryOriginalAFEndpoint432 _ L 0 (S.flatEnd a)
  flatScalar a:=actualOldOrdinaryOriginalColorAFFlat432 _ (S.flatScalar a) 0

def actualOldOrdinaryOriginalAGRatePair432(L:ℕ)(S:ActualOldOrdinaryOriginalSRatePair432 N M L Read)(z:ℂ):
    ActualOldOrdinaryOriginalRatePair432 (actualOldOrdinaryOriginalContourFineSite432 N M L)
      (fun y:ActualOldOrdinaryOriginalNativeSpin432 M=>actualOldOrdinaryOriginalSmoothRoot432 N M L y.1) Read where
  raw a:=actualOldOrdinaryOriginalColorAG432 (S.raw a) z
  flat a:=actualOldOrdinaryOriginalColorAG432 (S.flat a) 0
  shape a:=actualOldOrdinaryOriginalColorAGShape432 (S.shape a) z 0
  rawReserve a ha:=actualOldOrdinaryOriginalAGReserve432 (S.rawReserve a ha) z
  flatReserve a ha:=actualOldOrdinaryOriginalAGReserve432 (S.flatReserve a ha) 0
  rawEnd a:=actualOldOrdinaryOriginalAGEndpoint432 _ L z (S.rawEnd a)
  flatEnd a:=actualOldOrdinaryOriginalAGEndpoint432 _ L 0 (S.flatEnd a)
  flatScalar a:=actualOldOrdinaryOriginalColorAGFlat432 _ (S.flatScalar a) 0

def actualOldOrdinaryOriginalStationaryRatePair432(P Gin:ActualOldOrdinaryOriginalPRatePair432 N Read):
    ActualOldOrdinaryOriginalPRatePair432 N Read:=
  let O:=ActualOldOrdinaryOriginalRatePair432.one (fun x:ActualOldOrdinaryOriginalNativeSpin432 N=>x.1) Read
  O.add (((O.add (P.scale (-1) (-1))).mul Gin).mul P)

def actualOldOrdinaryOriginalGramRatePair432(L:ℕ)
    (S:ActualOldOrdinaryOriginalSRatePair432 N M L Read)(P B:ActualOldOrdinaryOriginalPRatePair432 N Read)
    (H:ActualOldOrdinaryOriginalHRatePair432 N M L Read)(z:ℂ):ActualOldOrdinaryOriginalARatePair432 N M L Read:=
  let RF:=(actualOldOrdinaryOriginalAFRatePair432 L S z).mul B
  let RFsharp:=((actualOldOrdinaryOriginalAFRatePair432 L S (star z)).mul B).adj
  let RG:=actualOldOrdinaryOriginalAGRatePair432 L S z
  let RGsharp:=(actualOldOrdinaryOriginalAGRatePair432 L S (star z)).adj
  let O:=ActualOldOrdinaryOriginalRatePair432.one (fun x:ActualOldOrdinaryOriginalNativeSpin432 M=>actualOldOrdinaryOriginalSmoothRoot432 N M L x.1) Read
  let Hc:=O.add (H.scale (-1) (-1))
  ((RF.mul P).mul RFsharp).add ((RG.mul Hc).mul RGsharp)

def actualOldOrdinaryOriginalCompressionRatePair432(L:ℕ)
    (S:ActualOldOrdinaryOriginalSRatePair432 N M L Read)(P Gin:ActualOldOrdinaryOriginalPRatePair432 N Read)
    (H:ActualOldOrdinaryOriginalHRatePair432 N M L Read)(A:ActualOldOrdinaryOriginalARatePair432 N M L Read)(z ζ:ℂ):
    ActualOldOrdinaryOriginalARatePair432 N M L Read:=
  let B:=actualOldOrdinaryOriginalStationaryRatePair432 P Gin
  let Z:=actualOldOrdinaryOriginalGramRatePair432 L S P B H z
  let O:=ActualOldOrdinaryOriginalRatePair432.one (actualOldOrdinaryOriginalContourFineSite432 N M L) Read
  (Z.add (O.scale (-ζ) (-ζ))).mul A

theorem actualOldOrdinaryOriginalCompressionRateRaw432(L:ℕ)
    (S:ActualOldOrdinaryOriginalSRatePair432 N M L Read)(P Gin:ActualOldOrdinaryOriginalPRatePair432 N Read)
    (H:ActualOldOrdinaryOriginalHRatePair432 N M L Read)(A:ActualOldOrdinaryOriginalARatePair432 N M L Read)(z ζ:ℂ)(a:ℝ):
    (actualOldOrdinaryOriginalCompressionRatePair432 L S P Gin H A z ζ).raw a=
      actualOldOrdinaryOriginalCompressionProduct432 (S.raw a) (P.raw a) (Gin.raw a) (H.raw a) z ζ (A.raw a):=rfl

theorem actualOldOrdinaryOriginalCompressionRateFlat432(L:ℕ)
    (S:ActualOldOrdinaryOriginalSRatePair432 N M L Read)(P Gin:ActualOldOrdinaryOriginalPRatePair432 N Read)
    (H:ActualOldOrdinaryOriginalHRatePair432 N M L Read)(A:ActualOldOrdinaryOriginalARatePair432 N M L Read)(z ζ:ℂ)(a:ℝ):
    (actualOldOrdinaryOriginalCompressionRatePair432 L S P Gin H A z ζ).flat a=
      actualOldOrdinaryOriginalCompressionProduct432 (S.flat a) (P.flat a) (Gin.flat a) (H.flat a) 0 ζ (A.flat a):=by
  unfold actualOldOrdinaryOriginalCompressionRatePair432 actualOldOrdinaryOriginalGramRatePair432 actualOldOrdinaryOriginalStationaryRatePair432
    actualOldOrdinaryOriginalCompressionProduct432 actualOldOrdinaryOriginalColorGram432 actualOldOrdinaryOriginalColorStationaryB432 actualOldOrdinaryOriginalColorStationaryC432
  simp only [ActualOldOrdinaryOriginalRatePair432.add,ActualOldOrdinaryOriginalRatePair432.mul,
    ActualOldOrdinaryOriginalRatePair432.adj,ActualOldOrdinaryOriginalRatePair432.scale,
    ActualOldOrdinaryOriginalRatePair432.one,actualOldOrdinaryOriginalAFRatePair432,actualOldOrdinaryOriginalAGRatePair432,
    star_zero]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalAFRatePair432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalAGRatePair432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalStationaryRatePair432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalGramRatePair432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCompressionRatePair432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCompressionRateRaw432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryOriginalCompressionRateFlat432
