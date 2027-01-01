import ActualFirstHeldAuthorPrimitiveBindings432

/-! Actual first and ordinary post-Wick graph and rooted log source.
Graph relative to the actual stationary output C; paired flat
zero-wave expression subtracted before abs. Scalar contour diagonal
is traced at each true compressed row, then anchored once to its
actual output parent. No target-slot multiplicity. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432
open Matrix
open scoped BigOperators Matrix
variable {N M:ℕ+}{Read:Type}

def actualFirstPhysicalGraphBank
    (L:ℕ)(hL:0<L)(Vf Vcolumn:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
    (readF readColumn:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read)
    (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z:ℂ):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  let H:=actualFirstColorH L hL Ustar cutC η K a readC
  let H0:=actualFirstColorH L hL (fun _=>1) cutC η K a readC
  let raw:=actualColorOutputGraph (actualFirstColorS L Vcolumn cutF a readColumn) H
      (actualColorStationaryC Gout H)
      (actualFirstCompressionKTBank L hL Vf Vcolumn Ustar cutF cutC
        η K a readF readColumn readC z) z
  let flat:=actualColorOutputGraph (actualFirstColorS L (fun _=>1) cutF a readColumn) H0
      (actualColorStationaryC (Gout.scale 0) H0)
      (actualFirstCompressionKTBank L hL (fun _=>1) (fun _=>1) (fun _=>1)
        cutF cutC η K a readF readColumn readC 0) 0
  actualColorGroupedOutputGraph raw flat (fun _ _=>Equiv.refl _) L Ustar readC a

def actualOrdinaryPhysicalGraphBank
    (W L:ℕ)(hW:0<W)(hL:0<L)
    (Vf Vcolumn:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
    (readF readColumn:(Paper.Lattice N×Fin 4)→List Read)
    (readC:(Paper.Lattice M×Fin 4)→List Read)
    (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
    (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)(z:ℂ):
    ActualCountableColorPath (SpinSite M) (SpinSite M) Read:=
  let H:=actualOrdinaryColorH W L hW hL Ustar cutC η K a readC
  let H0:=actualOrdinaryColorH W L hW hL (fun _=>1) cutC η K a readC
  let raw:=actualColorOutputGraph (actualOrdinaryColorS L Vcolumn cutF a readColumn) H
      (actualColorStationaryC Gout H)
      (actualOrdinaryCompressionKTBank W L hW hL Vf Vcolumn Ustar cutF cutC
        η K a readF readColumn readC Gin z) z
  let flat:=actualColorOutputGraph (actualOrdinaryColorS L (fun _=>1) cutF a readColumn) H0
      (actualColorStationaryC (Gout.scale 0) H0)
      (actualOrdinaryCompressionKTBank W L hW hL (fun _=>1) (fun _=>1) (fun _=>1)
        cutF cutC η K a readF readColumn readC (Gin.scale 0) 0) 0
  actualColorGroupedOutputGraph raw flat (fun _ _=>Equiv.refl _) L Ustar readC a

def actualCompressionRootParent (L:ℕ)(i:SpinCompression N M):Paper.Lattice M:=
  match i with
  | .inl f=>fun μ=>(f.val.1 μ).val/L
  | .inr g=>g.val.1

/-- Physical centered coordinate scalar anchor restored to the
actual author coarse site, with one representative spin/color.
Its numerical coefficient is already the full color trace and
one literal compressed spin root, so this chosen scalar slot
does not multiply by 12. -/
def actualCompressionScalarAuthorAnchor (L:ℕ)(cutC:Paper.Lattice M)
    (i:SpinCompression N M):Slot M:=
  slotEquiv M (actualCompressionRootParent L i+actualCenteredCoarseShift M cutC,0,0)

abbrev ActualPhysicalContourRootKey (A:ActualRootContourPathFamily (SpinCompression N M) Read):=
  Σ i:SpinCompression N M,(A.bank 0).Path i i

def actualPhysicalContourScalarPath (A F:ActualRootContourPathFamily (SpinCompression N M) Read)
    (matchPath:∀i,(A.bank 0).Path i i≃(F.bank 0).Path i i)
    (lo hi:ℝ)(p:ActualPhysicalContourRootKey A):ℂ:=
  actualRootLogPathDifference A F matchPath lo hi p.1 p.2

/-- Exact chosen finite root bank for closed scalar paths. This
contributes only the compression log relative to flat; actual
Iout−Iin and +u_f S_cl have their own true scalar root records
and are added by the original scalar ledger exactly once. -/
def actualPhysicalContourScalarFiniteBank
    (A F:ActualRootContourPathFamily (SpinCompression N M) Read)
    (matchPath:∀i,(A.bank 0).Path i i≃(F.bank 0).Path i i)
    (L:ℕ)(cutC:Paper.Lattice M)(lo hi:ℝ)
    (keep:Finset (ActualPhysicalContourRootKey A)):
    OriginalActualCompletePathMatrix948.PathMatrix (Slot M) (Slot M) where
  Path i j:= {p:keep // i=j ∧ actualCompressionScalarAuthorAnchor L cutC p.val.1=i}
  finite i j:=by classical infer_instance
  coef _ _ p:=actualPhysicalContourScalarPath A F matchPath lo hi p.val.val
  weight _ _ p:=(A.bank 0).weight p.val.val.1 p.val.val.1 p.val.val.2
  weight_nonneg _ _ p:=(A.bank 0).weight_nonneg _ _ _

end Step17Source.Occupied.Marked
