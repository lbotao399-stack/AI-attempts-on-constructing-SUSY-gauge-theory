import ActualOldHistorySymmetricBandReadAgreement432
import ActualCorrectedSymmetricWickJan02
import ActualOldHistoryLiteralWholeCompressionRead432

/-! Corrected split Fsigma and X, same literal original symmetric per-label read and shape algebra. Native replay pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open ActualCountablePathReadAgreement432
noncomputable section
variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X' Y Y' Vstar Vstar':Paper.GaugeField N)(U U':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rY rVs:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (hx:∀e,(∀b∈rX e,agree b)→X e=X' e)
variable (hy:∀e,(∀b∈rY e,agree b)→Y e=Y' e)
variable (hvs:∀e,(∀b∈rVs e,agree b)→Vstar e=Vstar' e)
variable (hu:∀e,(∀b∈rC e,agree b)→U e=U' e)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (hGin:ActualCountablePathReadAgreement432 Gin Gin' agree)


def actualCorrectedSymLiteralBAgreementJan02:
    ActualCountablePathReadAgreement432
      (actualOldHistorySymCurrentB432 hs Y cutF η K a rY Gin)
      (actualOldHistorySymCurrentB432 hs Y' cutF η K a rY Gin') agree:=
  (refl ActualCountableColorPath.one).add
    (hGin.actualHistoryLiteralStationaryC (actualOldHistorySymmetricProjectionReadAgreement432 Y Y' cutF rY 1 a hy hs η K))

def actualCorrectedSymLiteralRawProductAgreementJan02(z ζ:ℂ):
    ActualCountablePathReadAgreement432
      (actualCorrectedSymPairedCompressionExplicitIsoJan02 hs s X Y U cutF cutC η K a rX rY rC Gin z ζ).raw
      (actualCorrectedSymPairedCompressionExplicitIsoJan02 hs s X' Y' U' cutF cutC η K a rX rY rC Gin' z ζ).raw agree:=
  let hS:=actualFirstVariableSmoothReadAgreement432 (M:=M) X X' cutF rX 1 a hx s.L s.m
  let hP:=actualOldHistorySymmetricProjectionReadAgreement432 Y Y' cutF rY 1 a hy hs η K
  let hB:=actualCorrectedSymLiteralBAgreementJan02 hs Y Y' cutF η K a rY hy Gin Gin' hGin
  let hH:=actualOldHistorySymmetricProjectionReadAgreement432 U U' cutC rC s.L a hu (hs++[s]) η K
  let hC:=actualOldHistoryLiteralCorrectorAgreement432 (M:=M) X X' cutF rX a hx hs s ζ
  ((hS.gram hP hB hH z).add ((refl ActualCountableColorPath.one).scale (-ζ))).mul hC

def actualCorrectedSymLiteralResidualAgreementJan02(z ζ:ℂ)
    (hflat:let F:=actualCorrectedSymPairedCompressionExplicitIsoJan02 hs s X Y U cutF cutC η K a rX rY rC Gin z ζ
      let F':=actualCorrectedSymPairedCompressionExplicitIsoJan02 hs s X' Y' U' cutF cutC η K a rX rY rC Gin' z ζ
      let h:=actualCorrectedSymLiteralRawProductAgreementJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC
        hx hy hu Gin Gin' hGin z ζ
      ∀i j p,F.flat.coeff i j (F.shape i j p)=
        F'.flat.coeff i j (F'.shape i j (h.shape i j p))):
    ActualCountablePathReadAgreement432
      (actualCorrectedSymCompressionResidualExplicitIsoJan02 hs s X Y U cutF cutC η K a rX rY rC Gin z ζ)
      (actualCorrectedSymCompressionResidualExplicitIsoJan02 hs s X' Y' U' cutF cutC η K a rX rY rC Gin' z ζ) agree:=
  actualOldCompressionResidualReadAgreement432 _ _ s.L X X' rX a agree
    (actualCorrectedSymLiteralRawProductAgreementJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC
      hx hy hu Gin Gin' hGin z ζ) hflat hx

def actualCorrectedSymLiteralResolventAgreementJan02(z ζ:ℂ)
    (hE:ActualCountablePathReadAgreement432
      (actualCorrectedSymCompressionResidualExplicitIsoJan02 hs s X Y U cutF cutC η K a rX rY rC Gin z ζ)
      (actualCorrectedSymCompressionResidualExplicitIsoJan02 hs s X' Y' U' cutF cutC η K a rX rY rC Gin' z ζ) agree):
    ActualCountablePathReadAgreement432
      (actualCorrectedSymCompressionResolventExplicitIsoJan02 hs s X Y U cutF cutC η K a rX rY rC Gin z ζ)
      (actualCorrectedSymCompressionResolventExplicitIsoJan02 hs s X' Y' U' cutF cutC η K a rX rY rC Gin' z ζ) agree:=
  (actualOldHistoryLiteralCorrectorAgreement432 X X' cutF rX a hx hs s ζ).mul
    (series (fun _=>1) (fun j=>hE.pow j))

def actualCorrectedSymLiteralKTAgreementJan02(z:ℂ)
    (hZ:ActualCountablePathReadAgreement432
      (actualCorrectedSymCompressionResolventExplicitIsoJan02 hs s X Y U cutF cutC η K a rX rY rC Gin z 0)
      (actualCorrectedSymCompressionResolventExplicitIsoJan02 hs s X' Y' U' cutF cutC η K a rX rY rC Gin' z 0) agree):
    ActualCountablePathReadAgreement432
      (actualCorrectedSymKTExplicitJan02 hs s X Y U cutF cutC η K a rX rY rC Gin z)
      (actualCorrectedSymKTExplicitJan02 hs s X' Y' U' cutF cutC η K a rX rY rC Gin' z) agree:=
  (actualFirstVariableSmoothReadAgreement432 X X' cutF rX 1 a hx s.L s.m).KT
    (actualOldHistorySymmetricProjectionReadAgreement432 Y Y' cutF rY 1 a hy hs η K)
    (actualCorrectedSymLiteralBAgreementJan02 hs Y Y' cutF η K a rY hy Gin Gin' hGin)
    (actualOldHistorySymmetricProjectionReadAgreement432 U U' cutC rC s.L a hu (hs++[s]) η K)
    hZ z

def actualCorrectedSymLiteralRawWickAgreementJan02(z:ℂ)
    (hKT:ActualCountablePathReadAgreement432
      (actualCorrectedSymKTExplicitJan02 hs s X Y U cutF cutC η K a rX rY rC Gin z)
      (actualCorrectedSymKTExplicitJan02 hs s X' Y' U' cutF cutC η K a rX rY rC Gin' z) agree):
    ActualPhysicalWickReadAgreement432
      (actualCorrectedSymWickRawExplicitJan02 hs s X Y U cutF cutC η K a rX rY rC Gin z)
      (actualCorrectedSymWickRawExplicitJan02 hs s X' Y' U' cutF cutC η K a rX rY rC Gin' z) agree:=
  actualBuildPhysicalWickReadAgreement432
    (actualFirstVariableSmoothReadAgreement432 X X' cutF rX 1 a hx s.L s.m)
    (actualCorrectedSymLiteralBAgreementJan02 hs Y Y' cutF η K a rY hy Gin Gin' hGin)
    (actualOldHistorySymmetricProjectionReadAgreement432 Y Y' cutF rY 1 a hy hs η K)
    (actualOldHistorySymmetricProjectionReadAgreement432 U U' cutC rC s.L a hu (hs++[s]) η K)
    hKT z

def actualCorrectedSymLiteralSharpWickAgreementJan02(z:ℂ)
    (hraw:ActualPhysicalWickReadAgreement432
      (actualCorrectedSymWickRawExplicitJan02 hs s X Y U cutF cutC η K a rX rY rC Gin z)
      (actualCorrectedSymWickRawExplicitJan02 hs s X' Y' U' cutF cutC η K a rX rY rC Gin' z) agree)
    (hEp:let W0:=actualCorrectedSymWickRawExplicitJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rY rC (Gin.scale 0) 0
      let W0':=actualCorrectedSymWickRawExplicitJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rY rC (Gin'.scale 0) 0
      ∀i j p,W0.Ep.coeff i j ((actualCorrectedSymParticleBetweenIsoJan02 hs s X (fun _=>1) Y (fun _=>1) U (fun _=>1)
        cutF cutC η K a rX rX rY rY rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0).shape i j p)=
        W0'.Ep.coeff i j ((actualCorrectedSymParticleBetweenIsoJan02 hs s X' (fun _=>1) Y' (fun _=>1) U' (fun _=>1)
        cutF cutC η K a rX rX rY rY rC rC Gin' (Gin'.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0).shape i j (hraw.Ep.shape i j p)))
    (hEh:let W0:=actualCorrectedSymWickRawExplicitJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rY rC (Gin.scale 0) 0
      let W0':=actualCorrectedSymWickRawExplicitJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rY rC (Gin'.scale 0) 0
      ∀i j p,W0.Eh.coeff i j ((actualCorrectedSymHoleBetweenIsoJan02 hs s X (fun _=>1) Y (fun _=>1) U (fun _=>1)
        cutF cutC η K a rX rX rY rY rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0).shape i j p)=
        W0'.Eh.coeff i j ((actualCorrectedSymHoleBetweenIsoJan02 hs s X' (fun _=>1) Y' (fun _=>1) U' (fun _=>1)
        cutF cutC η K a rX rX rY rY rC rC Gin' (Gin'.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0).shape i j (hraw.Eh.shape i j p))):
    ActualPhysicalWickReadAgreement432
      (actualCorrectedSymSharpWickExplicitJan02 hs s X Y U cutF cutC η K a rX rY rC Gin Vstar rVs z)
      (actualCorrectedSymSharpWickExplicitJan02 hs s X' Y' U' cutF cutC η K a rX rY rC Gin' Vstar' rVs z) agree:=by
  let hp:=actualOldHistorySymmetricProjectionReadAgreement432 Vstar Vstar' cutF rVs 1 a hvs hs η K
  let W0:=actualCorrectedSymWickRawExplicitJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rY rC (Gin.scale 0) 0
  let W0':=actualCorrectedSymWickRawExplicitJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rY rC (Gin'.scale 0) 0
  unfold actualCorrectedSymSharpWickExplicitJan02
  refine ⟨hraw.plus,hraw.J,hraw.minus,hp,(refl _).add (hp.scale (-1)),
    hraw.M0,hraw.Mc,?_,?_⟩
  · exact (actualOldHistoryLiteralParticleAgreement432 X X' cutF rX a hx hs s).add
      (actualOldGroupedEndReadAgreement432 _ _ W0.Ep W0'.Ep
        (actualCorrectedSymParticleBetweenIsoJan02 hs s X (fun _=>1) Y (fun _=>1) U (fun _=>1)
        cutF cutC η K a rX rX rY rY rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0).shape (actualCorrectedSymParticleBetweenIsoJan02 hs s X' (fun _=>1) Y' (fun _=>1) U' (fun _=>1)
        cutF cutC η K a rX rX rY rY rC rC Gin' (Gin'.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0).shape
        (fun i=>actualSmoothRoot s.L i.1) X X' rX a agree hraw.Ep hEp hx)
  · exact (actualOldHistoryLiteralHoleAgreement432 X X' cutF rX a hx hs s).add
      (actualOldGroupedEndReadAgreement432 _ _ W0.Eh W0'.Eh
        (actualCorrectedSymHoleBetweenIsoJan02 hs s X (fun _=>1) Y (fun _=>1) U (fun _=>1)
        cutF cutC η K a rX rX rY rY rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0).shape (actualCorrectedSymHoleBetweenIsoJan02 hs s X' (fun _=>1) Y' (fun _=>1) U' (fun _=>1)
        cutF cutC η K a rX rX rY rY rC rC Gin' (Gin'.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0).shape
        Prod.fst X X' rX a agree hraw.Eh hEh hx)

variable (Gout Gout':ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
variable (hGout:ActualCountablePathReadAgreement432 Gout Gout' agree)

def actualCorrectedSymLiteralRawOutputGraphAgreementJan02(z:ℂ)
    (hKT:ActualCountablePathReadAgreement432
      (actualCorrectedSymKTExplicitJan02 hs s X Y U cutF cutC η K a rX rY rC Gin z)
      (actualCorrectedSymKTExplicitJan02 hs s X' Y' U' cutF cutC η K a rX rY rC Gin' z) agree):
    let H:=actualOldHistorySymCurrentH432 hs s U cutC η K a rC
    let H':=actualOldHistorySymCurrentH432 hs s U' cutC η K a rC
    ActualCountablePathReadAgreement432
      (actualColorOutputGraph (actualOldHistoryCurrentS432 s X cutF a rX) H
        (actualColorStationaryC Gout H) (actualCorrectedSymKTExplicitJan02 hs s X Y U cutF cutC η K a rX rY rC Gin z) z)
      (actualColorOutputGraph (actualOldHistoryCurrentS432 s X' cutF a rX) H'
        (actualColorStationaryC Gout' H') (actualCorrectedSymKTExplicitJan02 hs s X' Y' U' cutF cutC η K a rX rY rC Gin' z) z) agree:=
  let hS:=actualFirstVariableSmoothReadAgreement432 X X' cutF rX 1 a hx s.L s.m
  let hH:=actualOldHistorySymmetricProjectionReadAgreement432 U U' cutC rC s.L a hu (hs++[s]) η K
  hS.outGraph hH (hGout.actualHistoryLiteralStationaryC hH) hKT z

end
end Step17Source.Occupied.Marked
