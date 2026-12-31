import ActualOldHistorySymmetricBandReadAgreement432
import ActualOldHistorySymmetricSameXExplicitWick432
import ActualOldHistoryLiteralWholeCompressionRead432

/-! Actual old chosen symmetric primitive raw/flat compression and all nine Wick role read maps. Same physical transformed labels and direct independent P1, no offcap projection claim. Source-only. -/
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


def actualOldHistorySymLiteralBAgreement432:
    ActualCountablePathReadAgreement432
      (actualOldHistorySymCurrentB432 hs X cutF η K a rX Gin)
      (actualOldHistorySymCurrentB432 hs X' cutF η K a rX Gin') agree:=
  (refl ActualCountableColorPath.one).add
    (hGin.actualHistoryLiteralStationaryC (actualOldHistorySymmetricProjectionReadAgreement432 X X' cutF rX 1 a hx hs η K))

def actualOldHistorySymLiteralRawProductAgreement432(z ζ:ℂ):
    ActualCountablePathReadAgreement432
      (actualOldHistorySymPairedCompressionExplicitIso432 hs s X U cutF cutC η K a rX rC Gin z ζ).raw
      (actualOldHistorySymPairedCompressionExplicitIso432 hs s X' U' cutF cutC η K a rX rC Gin' z ζ).raw agree:=
  let hS:=actualFirstVariableSmoothReadAgreement432 (M:=M) X X' cutF rX 1 a hx s.L s.m
  let hP:=actualOldHistorySymmetricProjectionReadAgreement432 X X' cutF rX 1 a hx hs η K
  let hB:=actualOldHistorySymLiteralBAgreement432 hs X X' cutF η K a rX hx Gin Gin' hGin
  let hH:=actualOldHistorySymmetricProjectionReadAgreement432 U U' cutC rC s.L a hu (hs++[s]) η K
  let hC:=actualOldHistoryLiteralCorrectorAgreement432 (M:=M) X X' cutF rX a hx hs s ζ
  ((hS.gram hP hB hH z).add ((refl ActualCountableColorPath.one).scale (-ζ))).mul hC

def actualOldHistorySymLiteralResidualAgreement432(z ζ:ℂ)
    (hflat:let F:=actualOldHistorySymPairedCompressionExplicitIso432 hs s X U cutF cutC η K a rX rC Gin z ζ
      let F':=actualOldHistorySymPairedCompressionExplicitIso432 hs s X' U' cutF cutC η K a rX rC Gin' z ζ
      let h:=actualOldHistorySymLiteralRawProductAgreement432 hs s X X' U U' cutF cutC η K a rX rC
        hx hu Gin Gin' hGin z ζ
      ∀i j p,F.flat.coeff i j (F.shape i j p)=
        F'.flat.coeff i j (F'.shape i j (h.shape i j p))):
    ActualCountablePathReadAgreement432
      (actualOldHistorySymCompressionResidualExplicitIso432 hs s X U cutF cutC η K a rX rC Gin z ζ)
      (actualOldHistorySymCompressionResidualExplicitIso432 hs s X' U' cutF cutC η K a rX rC Gin' z ζ) agree:=
  actualOldCompressionResidualReadAgreement432 _ _ s.L X X' rX a agree
    (actualOldHistorySymLiteralRawProductAgreement432 hs s X X' U U' cutF cutC η K a rX rC
      hx hu Gin Gin' hGin z ζ) hflat hx

def actualOldHistorySymLiteralResolventAgreement432(z ζ:ℂ)
    (hE:ActualCountablePathReadAgreement432
      (actualOldHistorySymCompressionResidualExplicitIso432 hs s X U cutF cutC η K a rX rC Gin z ζ)
      (actualOldHistorySymCompressionResidualExplicitIso432 hs s X' U' cutF cutC η K a rX rC Gin' z ζ) agree):
    ActualCountablePathReadAgreement432
      (actualOldHistorySymCompressionResolventExplicitIso432 hs s X U cutF cutC η K a rX rC Gin z ζ)
      (actualOldHistorySymCompressionResolventExplicitIso432 hs s X' U' cutF cutC η K a rX rC Gin' z ζ) agree:=
  (actualOldHistoryLiteralCorrectorAgreement432 X X' cutF rX a hx hs s ζ).mul
    (series (fun _=>1) (fun j=>hE.pow j))

def actualOldHistorySymLiteralKTAgreement432(z:ℂ)
    (hZ:ActualCountablePathReadAgreement432
      (actualOldHistorySymCompressionResolventExplicitIso432 hs s X U cutF cutC η K a rX rC Gin z 0)
      (actualOldHistorySymCompressionResolventExplicitIso432 hs s X' U' cutF cutC η K a rX rC Gin' z 0) agree):
    ActualCountablePathReadAgreement432
      (actualOldHistorySymKTExplicit432 hs s X U cutF cutC η K a rX rC Gin z)
      (actualOldHistorySymKTExplicit432 hs s X' U' cutF cutC η K a rX rC Gin' z) agree:=
  (actualFirstVariableSmoothReadAgreement432 X X' cutF rX 1 a hx s.L s.m).KT
    (actualOldHistorySymmetricProjectionReadAgreement432 X X' cutF rX 1 a hx hs η K)
    (actualOldHistorySymLiteralBAgreement432 hs X X' cutF η K a rX hx Gin Gin' hGin)
    (actualOldHistorySymmetricProjectionReadAgreement432 U U' cutC rC s.L a hu (hs++[s]) η K)
    hZ z

def actualOldHistorySymLiteralRawWickAgreement432(z:ℂ)
    (hKT:ActualCountablePathReadAgreement432
      (actualOldHistorySymKTExplicit432 hs s X U cutF cutC η K a rX rC Gin z)
      (actualOldHistorySymKTExplicit432 hs s X' U' cutF cutC η K a rX rC Gin' z) agree):
    ActualPhysicalWickReadAgreement432
      (actualOldHistorySymWickRawExplicit432 hs s X U cutF cutC η K a rX rC Gin z)
      (actualOldHistorySymWickRawExplicit432 hs s X' U' cutF cutC η K a rX rC Gin' z) agree:=
  actualBuildPhysicalWickReadAgreement432
    (actualFirstVariableSmoothReadAgreement432 X X' cutF rX 1 a hx s.L s.m)
    (actualOldHistorySymLiteralBAgreement432 hs X X' cutF η K a rX hx Gin Gin' hGin)
    (actualOldHistorySymmetricProjectionReadAgreement432 X X' cutF rX 1 a hx hs η K)
    (actualOldHistorySymmetricProjectionReadAgreement432 U U' cutC rC s.L a hu (hs++[s]) η K)
    hKT z

def actualOldHistorySymLiteralSharpWickAgreement432(z:ℂ)
    (hraw:ActualPhysicalWickReadAgreement432
      (actualOldHistorySymWickRawExplicit432 hs s X U cutF cutC η K a rX rC Gin z)
      (actualOldHistorySymWickRawExplicit432 hs s X' U' cutF cutC η K a rX rC Gin' z) agree)
    (hEp:let W0:=actualOldHistorySymWickRawExplicit432 hs s (fun _=>1) (fun _=>1)
        cutF cutC η K a rX rC (Gin.scale 0) 0
      let W0':=actualOldHistorySymWickRawExplicit432 hs s (fun _=>1) (fun _=>1)
        cutF cutC η K a rX rC (Gin'.scale 0) 0
      ∀i j p,W0.Ep.coeff i j ((actualOldHistorySymParticleBetweenIso432 hs s X (fun _=>1) U (fun _=>1)
        cutF cutC η K a rX rX rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0).shape i j p)=
        W0'.Ep.coeff i j ((actualOldHistorySymParticleBetweenIso432 hs s X' (fun _=>1) U' (fun _=>1)
        cutF cutC η K a rX rX rC rC Gin' (Gin'.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0).shape i j (hraw.Ep.shape i j p)))
    (hEh:let W0:=actualOldHistorySymWickRawExplicit432 hs s (fun _=>1) (fun _=>1)
        cutF cutC η K a rX rC (Gin.scale 0) 0
      let W0':=actualOldHistorySymWickRawExplicit432 hs s (fun _=>1) (fun _=>1)
        cutF cutC η K a rX rC (Gin'.scale 0) 0
      ∀i j p,W0.Eh.coeff i j ((actualOldHistorySymHoleBetweenIso432 hs s X (fun _=>1) U (fun _=>1)
        cutF cutC η K a rX rX rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0).shape i j p)=
        W0'.Eh.coeff i j ((actualOldHistorySymHoleBetweenIso432 hs s X' (fun _=>1) U' (fun _=>1)
        cutF cutC η K a rX rX rC rC Gin' (Gin'.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0).shape i j (hraw.Eh.shape i j p))):
    ActualPhysicalWickReadAgreement432
      (actualOldHistorySymSharpWickExplicit432 hs s X Vstar U cutF cutC η K a rX rVs rC Gin z)
      (actualOldHistorySymSharpWickExplicit432 hs s X' Vstar' U' cutF cutC η K a rX rVs rC Gin' z) agree:=by
  let hp:=actualOldHistorySymmetricProjectionReadAgreement432 Vstar Vstar' cutF rVs 1 a hvs hs η K
  let W0:=actualOldHistorySymWickRawExplicit432 hs s (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rC (Gin.scale 0) 0
  let W0':=actualOldHistorySymWickRawExplicit432 hs s (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rC (Gin'.scale 0) 0
  unfold actualOldHistorySymSharpWickExplicit432
  refine ⟨hraw.plus,hraw.J,hraw.minus,hp,(refl _).add (hp.scale (-1)),
    hraw.M0,hraw.Mc,?_,?_⟩
  · exact (actualOldHistoryLiteralParticleAgreement432 X X' cutF rX a hx hs s).add
      (actualOldGroupedEndReadAgreement432 _ _ W0.Ep W0'.Ep
        (actualOldHistorySymParticleBetweenIso432 hs s X (fun _=>1) U (fun _=>1)
        cutF cutC η K a rX rX rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0).shape (actualOldHistorySymParticleBetweenIso432 hs s X' (fun _=>1) U' (fun _=>1)
        cutF cutC η K a rX rX rC rC Gin' (Gin'.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0).shape
        (fun i=>actualSmoothRoot s.L i.1) X X' rX a agree hraw.Ep hEp hx)
  · exact (actualOldHistoryLiteralHoleAgreement432 X X' cutF rX a hx hs s).add
      (actualOldGroupedEndReadAgreement432 _ _ W0.Eh W0'.Eh
        (actualOldHistorySymHoleBetweenIso432 hs s X (fun _=>1) U (fun _=>1)
        cutF cutC η K a rX rX rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0).shape (actualOldHistorySymHoleBetweenIso432 hs s X' (fun _=>1) U' (fun _=>1)
        cutF cutC η K a rX rX rC rC Gin' (Gin'.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0).shape
        Prod.fst X X' rX a agree hraw.Eh hEh hx)

variable (Gout Gout':ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
variable (hGout:ActualCountablePathReadAgreement432 Gout Gout' agree)

def actualOldHistorySymLiteralRawOutputGraphAgreement432(z:ℂ)
    (hKT:ActualCountablePathReadAgreement432
      (actualOldHistorySymKTExplicit432 hs s X U cutF cutC η K a rX rC Gin z)
      (actualOldHistorySymKTExplicit432 hs s X' U' cutF cutC η K a rX rC Gin' z) agree):
    let H:=actualOldHistorySymCurrentH432 hs s U cutC η K a rC
    let H':=actualOldHistorySymCurrentH432 hs s U' cutC η K a rC
    ActualCountablePathReadAgreement432
      (actualColorOutputGraph (actualOldHistoryCurrentS432 s X cutF a rX) H
        (actualColorStationaryC Gout H) (actualOldHistorySymKTExplicit432 hs s X U cutF cutC η K a rX rC Gin z) z)
      (actualColorOutputGraph (actualOldHistoryCurrentS432 s X' cutF a rX) H'
        (actualColorStationaryC Gout' H') (actualOldHistorySymKTExplicit432 hs s X' U' cutF cutC η K a rX rC Gin' z) z) agree:=
  let hS:=actualFirstVariableSmoothReadAgreement432 X X' cutF rX 1 a hx s.L s.m
  let hH:=actualOldHistorySymmetricProjectionReadAgreement432 U U' cutC rC s.L a hu (hs++[s]) η K
  hS.outGraph hH (hGout.actualHistoryLiteralStationaryC hH) hKT z

end
end Step17Source.Occupied.Marked
