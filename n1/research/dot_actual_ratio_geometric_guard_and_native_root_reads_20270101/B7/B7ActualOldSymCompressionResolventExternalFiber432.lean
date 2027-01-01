import B7ActualOldCompressionExternalFiber432
import ActualOldHistorySymmetricSameXExplicitWick432

/-! Exact geometric external-spin shape of the true raw-minus-flat
grouped residual, actual countable corrected inverse and sharp
End correction. Flat label transport affects coefficient only;
actual raw path and its full physical transport reads retained.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
noncomputable section
variable {N M:ℕ+}{Read:Type}
local notation "Fiber"=>ActualOldColorPathExternalFiber432
local notation "P"=>actualOldCompressionPhysicalEndpoint432

def actualOldCompressionProductExternal432
    {S:ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
    {Q B:ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    {H:ActualCountableColorPath (SpinSite M) (SpinSite M) Read}
    {A:ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read}
    (s:Fiber S Prod.fst Prod.fst)(q:Fiber Q Prod.fst Prod.fst)
    (b:Fiber B Prod.fst Prod.fst)(h:Fiber H Prod.fst Prod.fst)
    (a:Fiber A P P)(z ζ:ℂ):
    Fiber (actualCompressionProductBank S Q B H z ζ A) P P:=
  ((actualOldColorGramExternal432 s q b h z).add
    ((ActualOldColorPathExternalFiber432.one _).scale (-ζ))).mul a

def actualOldCompressionResidualExternal432
    (F:ActualCompressionRawFlatPaths (Read:=Read) (SpinCompression N M))
    (f:Fiber F.raw P P)(L:ℕ)(V:Paper.GaugeField N)
    (readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ):
    Fiber (actualCompressionGroupedResidual F L V readMap a) P P where
  shape:=f.shape
  sameLift:=f.sameLift
  sameRead i i' j j' hi hj p:=by
    simp only [actualCompressionGroupedResidual]
    rw [f.sameRead i i' j j' hi hj p,f.sameLift i i' j j' hi hj p,
      actualOldCompressionSameFiberSite432 L i i' hi]
  sameWeight i i' j j' hi hj p:=by
    simp only [actualCompressionGroupedResidual]
    rw [f.sameWeight i i' j j' hi hj p,f.sameLift i i' j j' hi hj p]

def actualOldCompressionInverseExternal432
    {A E:ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read}
    (a:Fiber A P P)(e:Fiber E P P):
    Fiber (actualCompressionCountableInverse A E) P P:=
  a.mul (ActualOldColorPathExternalFiber432.series (fun _=>1) (E.pow) e.pow)

def actualOldGroupedEndExternal432
    {I J X Y:Type}{raw flat:ActualCountableColorPath I J Read}
    {l:I→X}{m:J→Y}
    (f:Fiber raw l m)(shape:∀i j,raw.Path i j≃flat.Path i j)
    (site:I→Paper.Lattice N)(siteEq:∀i i',l i=l i'→site i=site i')
    (V:Paper.GaugeField N)(readMap:(Paper.Lattice N×Fin 4)→List Read)(a:ℝ):
    Fiber (actualGroupedEndDifference raw flat shape site V readMap a) l m where
  shape:=f.shape
  sameLift:=f.sameLift
  sameRead i i' j j' hi hj p:=by
    simp only [actualGroupedEndDifference]
    rw [f.sameRead i i' j j' hi hj p,f.sameLift i i' j j' hi hj p,siteEq i i' hi]
  sameWeight i i' j j' hi hj p:=by
    simp only [actualGroupedEndDifference]
    rw [f.sameWeight i i' j j' hi hj p,f.sameLift i i' j j' hi hj p]

variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (g:Fiber Gin Prod.fst Prod.fst)

def actualOldHistorySymCompressionResolventExternal432(z ζ:ℂ):
    Fiber (actualOldHistorySymCompressionResolventExplicitIso432 hs s X Ustar cutF cutC η K a
      rX rC Gin z ζ) P P:=
  let hS:=actualOldHistoryCurrentSExternal432 (M:=M) s X cutF a rX
  let hP:=actualOldHistorySymmetricProjectionExternal432 hs X cutF η K rX 1 a
  let hB:=(ActualOldColorPathExternalFiber432.one _).add (actualOldColorStationaryCExternal432 g hP)
  let hH:=actualOldHistorySymmetricProjectionExternal432 (hs++[s]) Ustar cutC η K rC s.L a
  let hA:=actualOldHistoryCellCorrectorExternal432 hs s ζ X cutF rX a
  let hprod:=actualOldCompressionProductExternal432 hS hP hB hH hA z ζ
  let F:=actualOldHistorySymPairedCompressionExplicitIso432 hs s X Ustar cutF cutC η K a rX rC Gin z ζ
  actualOldCompressionInverseExternal432 hA (actualOldCompressionResidualExternal432 F hprod s.L X rX a)

end
end Step17Source.Occupied.Marked
