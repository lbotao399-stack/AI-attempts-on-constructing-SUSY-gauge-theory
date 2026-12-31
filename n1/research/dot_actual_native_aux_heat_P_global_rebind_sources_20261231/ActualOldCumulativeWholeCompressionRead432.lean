import ActualOldCumulativePrimitiveReadAgreement432
import ActualOldFirstSharpWickReadAgreement432
import ActualOldStationaryDegreePathReadAgreement432

/-! The literal later same-X cumulative physical Gram, common
Neumann inverse, P1=Vstar and sharp endpoint/graph/contour reads.
Incoming and outgoing measured stationary banks are both frozen
actual role bank values with the earlier complete read relations.
The flat-label receipt is kept explicit pending native proof
of the same structural label recursion (no numeric zero pruning). -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open ActualCountablePathReadAgreement432
noncomputable section
variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X' Vstar Vstar':Paper.GaugeField N)(U U':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rVs:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (hx:∀e,(∀b∈rX e,agree b)→X e=X' e)
variable (hvs:∀e,(∀b∈rVs e,agree b)→Vstar e=Vstar' e)
variable (hu:∀e,(∀b∈rC e,agree b)→U e=U' e)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (hGin:ActualCountablePathReadAgreement432 Gin Gin' agree)

namespace ActualCountablePathReadAgreement432
variable {I:Type}
variable {G G' P P':ActualCountableColorPath (SpinSite N) (SpinSite N) Read}

def actualStationaryC (hg:ActualCountablePathReadAgreement432 G G' agree)
    (hp:ActualCountablePathReadAgreement432 P P' agree):
    ActualCountablePathReadAgreement432 (actualColorStationaryC G P)
      (actualColorStationaryC G' P') agree:=
  (((refl ActualCountableColorPath.one).add (hp.scale (-1))).mul hg).mul hp
end ActualCountablePathReadAgreement432

def actualOldCumulativeBAgreement432:
    ActualCountablePathReadAgreement432
      (actualOrdinaryCumulativeB hs X cutF η K a rX Gin)
      (actualOrdinaryCumulativeB hs X' cutF η K a rX Gin') agree:=
  (refl ActualCountableColorPath.one).add
    (hGin.actualStationaryC (actualOldHistoryBandProjectionAgreement432 X X' cutF rX 1 a hx hs η K))

def actualOldCumulativeRawProductAgreement432(z ζ:ℂ):
    ActualCountablePathReadAgreement432
      (actualOrdinaryCumulativePairProduct hs s X U cutF cutC η K a rX rC Gin z ζ).raw
      (actualOrdinaryCumulativePairProduct hs s X' U' cutF cutC η K a rX rC Gin' z ζ).raw agree:=
  let hS:=actualFirstVariableSmoothReadAgreement432 (M:=M) X X' cutF rX 1 a hx s.L s.m
  let hP:=actualOldHistoryBandProjectionAgreement432 X X' cutF rX 1 a hx hs η K
  let hB:=actualOldCumulativeBAgreement432 hs X X' cutF η K a rX hx Gin Gin' hGin
  let hH:=actualOldHistoryBandProjectionAgreement432 U U' cutC rC s.L a hu (hs++[s]) η K
  let hC:=actualOldHistoryCorrectorAgreement432 (M:=M) X X' cutF rX a hx hs s ζ
  ((hS.gram hP hB hH z).add ((refl ActualCountableColorPath.one).scale (-ζ))).mul hC

def actualOldCumulativeResidualAgreement432(z ζ:ℂ)
    (hflat:let F:=actualOrdinaryCumulativePairProduct hs s X U cutF cutC η K a rX rC Gin z ζ
      let F':=actualOrdinaryCumulativePairProduct hs s X' U' cutF cutC η K a rX rC Gin' z ζ
      let h:=actualOldCumulativeRawProductAgreement432 hs s X X' U U' cutF cutC η K a rX rC
        hx hu Gin Gin' hGin z ζ
      ∀i j p,F.flat.coeff i j (F.shape i j p)=
        F'.flat.coeff i j (F'.shape i j (h.shape i j p))):
    ActualCountablePathReadAgreement432
      (actualOrdinaryCumulativeResidual hs s X U cutF cutC η K a rX rC Gin z ζ)
      (actualOrdinaryCumulativeResidual hs s X' U' cutF cutC η K a rX rC Gin' z ζ) agree:=
  actualOldCompressionResidualReadAgreement432 _ _ s.L X X' rX a agree
    (actualOldCumulativeRawProductAgreement432 hs s X X' U U' cutF cutC η K a rX rC
      hx hu Gin Gin' hGin z ζ) hflat hx

def actualOldCumulativeResolventAgreement432(z ζ:ℂ)
    (hE:ActualCountablePathReadAgreement432
      (actualOrdinaryCumulativeResidual hs s X U cutF cutC η K a rX rC Gin z ζ)
      (actualOrdinaryCumulativeResidual hs s X' U' cutF cutC η K a rX rC Gin' z ζ) agree):
    ActualCountablePathReadAgreement432
      (actualOrdinaryCumulativeResolvent hs s X U cutF cutC η K a rX rC Gin z ζ)
      (actualOrdinaryCumulativeResolvent hs s X' U' cutF cutC η K a rX rC Gin' z ζ) agree:=
  (actualOldHistoryCorrectorAgreement432 X X' cutF rX a hx hs s ζ).mul
    (series (fun _=>1) (fun j=>hE.pow j))

def actualOldCumulativeKTAgreement432(z:ℂ)
    (hZ:ActualCountablePathReadAgreement432
      (actualOrdinaryCumulativeResolvent hs s X U cutF cutC η K a rX rC Gin z 0)
      (actualOrdinaryCumulativeResolvent hs s X' U' cutF cutC η K a rX rC Gin' z 0) agree):
    ActualCountablePathReadAgreement432
      (actualOrdinaryCumulativeKT hs s X U cutF cutC η K a rX rC Gin z)
      (actualOrdinaryCumulativeKT hs s X' U' cutF cutC η K a rX rC Gin' z) agree:=
  (actualFirstVariableSmoothReadAgreement432 X X' cutF rX 1 a hx s.L s.m).KT
    (actualOldHistoryBandProjectionAgreement432 X X' cutF rX 1 a hx hs η K)
    (actualOldCumulativeBAgreement432 hs X X' cutF η K a rX hx Gin Gin' hGin)
    (actualOldHistoryBandProjectionAgreement432 U U' cutC rC s.L a hu (hs++[s]) η K)
    hZ z

def actualOldCumulativeContourAgreement432(z:ℂ)
    (hz:∀ζ,ActualCountablePathReadAgreement432
      (actualOrdinaryCumulativeResolvent hs s X U cutF cutC η K a rX rC Gin z ζ)
      (actualOrdinaryCumulativeResolvent hs s X' U' cutF cutC η K a rX rC Gin' z ζ) agree)
    (hshape:∀ζ i j p,(hz ζ).shape i j p=(hz 0).shape i j p):
    ActualRootContourReadAgreement432
      (actualOrdinaryCumulativeContour hs s X U cutF cutC η K a rX rC Gin z)
      (actualOrdinaryCumulativeContour hs s X' U' cutF cutC η K a rX rC Gin' z) agree where
  atZero:=hz 0
  atValue:=hz
  transportA _ _ _ _:=rfl
  commute ζ i j p:=hshape ζ i j p

def actualOldCumulativeRawWickAgreement432(z:ℂ)
    (hKT:ActualCountablePathReadAgreement432
      (actualOrdinaryCumulativeKT hs s X U cutF cutC η K a rX rC Gin z)
      (actualOrdinaryCumulativeKT hs s X' U' cutF cutC η K a rX rC Gin' z) agree):
    ActualPhysicalWickReadAgreement432
      (actualOrdinaryCumulativeWickRaw hs s X U cutF cutC η K a rX rC Gin z)
      (actualOrdinaryCumulativeWickRaw hs s X' U' cutF cutC η K a rX rC Gin' z) agree:=
  actualBuildPhysicalWickReadAgreement432
    (actualFirstVariableSmoothReadAgreement432 X X' cutF rX 1 a hx s.L s.m)
    (actualOldCumulativeBAgreement432 hs X X' cutF η K a rX hx Gin Gin' hGin)
    (actualOldHistoryBandProjectionAgreement432 X X' cutF rX 1 a hx hs η K)
    (actualOldHistoryBandProjectionAgreement432 U U' cutC rC s.L a hu (hs++[s]) η K)
    hKT z

def actualOldCumulativeSharpWickAgreement432(z:ℂ)
    (hraw:ActualPhysicalWickReadAgreement432
      (actualOrdinaryCumulativeWickRaw hs s X U cutF cutC η K a rX rC Gin z)
      (actualOrdinaryCumulativeWickRaw hs s X' U' cutF cutC η K a rX rC Gin' z) agree)
    (hEp:let W0:=actualOrdinaryCumulativeWickRaw hs s (fun _=>1) (fun _=>1)
        cutF cutC η K a rX rC (Gin.scale 0) 0
      let W0':=actualOrdinaryCumulativeWickRaw hs s (fun _=>1) (fun _=>1)
        cutF cutC η K a rX rC (Gin'.scale 0) 0
      ∀i j p,W0.Ep.coeff i j p=W0'.Ep.coeff i j (hraw.Ep.shape i j p))
    (hEh:let W0:=actualOrdinaryCumulativeWickRaw hs s (fun _=>1) (fun _=>1)
        cutF cutC η K a rX rC (Gin.scale 0) 0
      let W0':=actualOrdinaryCumulativeWickRaw hs s (fun _=>1) (fun _=>1)
        cutF cutC η K a rX rC (Gin'.scale 0) 0
      ∀i j p,W0.Eh.coeff i j p=W0'.Eh.coeff i j (hraw.Eh.shape i j p)):
    ActualPhysicalWickReadAgreement432
      (actualOrdinaryCumulativeSharpWickDistinctP1 hs s X Vstar U cutF cutC η K a rX rVs rC Gin z)
      (actualOrdinaryCumulativeSharpWickDistinctP1 hs s X' Vstar' U' cutF cutC η K a rX rVs rC Gin' z) agree:=by
  let hp:=actualOldHistoryBandProjectionAgreement432 Vstar Vstar' cutF rVs 1 a hvs hs η K
  let W0:=actualOrdinaryCumulativeWickRaw hs s (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rC (Gin.scale 0) 0
  let W0':=actualOrdinaryCumulativeWickRaw hs s (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rC (Gin'.scale 0) 0
  unfold actualOrdinaryCumulativeSharpWickDistinctP1
  refine ⟨hraw.plus,hraw.J,hraw.minus,hp,(refl _).add (hp.scale (-1)),
    hraw.M0,hraw.Mc,?_,?_⟩
  · exact (actualOldHistoryParticleAgreement432 X X' cutF rX a hx hs s).add
      (actualOldGroupedEndReadAgreement432 _ _ W0.Ep W0'.Ep
        (fun _ _=>Equiv.refl _) (fun _ _=>Equiv.refl _)
        (fun i=>actualSmoothRoot s.L i.1) X X' rX a agree hraw.Ep hEp hx)
  · exact (actualOldHistoryHoleAgreement432 X X' cutF rX a hx hs s).add
      (actualOldGroupedEndReadAgreement432 _ _ W0.Eh W0'.Eh
        (fun _ _=>Equiv.refl _) (fun _ _=>Equiv.refl _)
        Prod.fst X X' rX a agree hraw.Eh hEh hx)

variable (Gout Gout':ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
variable (hGout:ActualCountablePathReadAgreement432 Gout Gout' agree)

def actualOldCumulativeRawOutputGraphAgreement432(z:ℂ)
    (hKT:ActualCountablePathReadAgreement432
      (actualOrdinaryCumulativeKT hs s X U cutF cutC η K a rX rC Gin z)
      (actualOrdinaryCumulativeKT hs s X' U' cutF cutC η K a rX rC Gin' z) agree):
    let H:=actualOrdinaryCumulativeH hs s U cutC η K a rC
    let H':=actualOrdinaryCumulativeH hs s U' cutC η K a rC
    ActualCountablePathReadAgreement432
      (actualColorOutputGraph (actualOrdinaryCumulativeS s X cutF a rX) H
        (actualColorStationaryC Gout H) (actualOrdinaryCumulativeKT hs s X U cutF cutC η K a rX rC Gin z) z)
      (actualColorOutputGraph (actualOrdinaryCumulativeS s X' cutF a rX) H'
        (actualColorStationaryC Gout' H') (actualOrdinaryCumulativeKT hs s X' U' cutF cutC η K a rX rC Gin' z) z) agree:=
  let hS:=actualFirstVariableSmoothReadAgreement432 X X' cutF rX 1 a hx s.L s.m
  let hH:=actualOldHistoryBandProjectionAgreement432 U U' cutC rC s.L a hu (hs++[s]) η K
  hS.outGraph hH (hGout.actualStationaryC hH) hKT z

end
end Step17Source.Occupied.Marked
