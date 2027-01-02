import ActualCorrectedSymmetricWickJan02
import B7ActualOldHistorySymSharpWickExternalFiber432
import B7ActualOldResolvedWickSiteCommonExternalFiber432

/-! Literal corrected external-spin geometry of the actual complete
symmetric nine-bank. Unlike old same-X source, P0/B0 are on compatible
F, current S/cell/root transport on raw X, and final P1/Pc on repaired
Vs. No independent numerical fit or per-spin arbitrary kept shape.
Source-only native. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
variable {N M:ℕ+}{Read:Type}
local notation "Fiber"=>ActualOldColorPathExternalFiber432
local notation "P"=>actualOldCompressionPhysicalEndpoint432
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X F:Paper.GaugeField N)(Ustar:Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rF:(Paper.Lattice N×Fin 4)→List Read)
variable (rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (g:Fiber Gin Prod.fst Prod.fst)

def actualCorrectedSymCompressionResolventExternalJan02(z ζ:ℂ):
    Fiber (actualCorrectedSymCompressionResolventExplicitIsoJan02 hs s X F Ustar cutF cutC η K a
      rX rF rC Gin z ζ) P P:=
  let hS:=actualOldHistoryCurrentSExternal432 (M:=M) s X cutF a rX
  let hP:=actualOldHistorySymmetricProjectionExternal432 hs F cutF η K rF 1 a
  let hB:=(ActualOldColorPathExternalFiber432.one _).add (actualOldColorStationaryCExternal432 g hP)
  let hH:=actualOldHistorySymmetricProjectionExternal432 (hs++[s]) Ustar cutC η K rC s.L a
  let hA:=actualOldHistoryCellCorrectorExternal432 hs s ζ X cutF rX a
  let hprod:=actualOldCompressionProductExternal432 hS hP hB hH hA z ζ
  let pair:=actualCorrectedSymPairedCompressionExplicitIsoJan02 hs s X F Ustar cutF cutC η K a
    rX rF rC Gin z ζ
  actualOldCompressionInverseExternal432 hA (actualOldCompressionResidualExternal432 pair hprod s.L X rX a)

def actualCorrectedSymWickRawExternalJan02(z:ℂ):
    ActualOldWickPrimitiveExternal432
      (actualCorrectedSymWickRawExplicitJan02 hs s X F Ustar cutF cutC η K a rX rF rC Gin z):=
  let hS:=actualOldHistoryCurrentSExternal432 (M:=M) s X cutF a rX
  let hP:=actualOldHistorySymmetricProjectionExternal432 hs F cutF η K rF 1 a
  let hB:=(ActualOldColorPathExternalFiber432.one _).add (actualOldColorStationaryCExternal432 g hP)
  let hH:=actualOldHistorySymmetricProjectionExternal432 (hs++[s]) Ustar cutC η K rC s.L a
  let hZ:=actualCorrectedSymCompressionResolventExternalJan02 hs s X F Ustar cutF cutC η K a
    rX rF rC Gin g z 0
  let hKT:=actualOldColorKTExternal432 hS hP hB hH hZ z
  actualOldBuildWickPrimitiveExternal432 hS hB hP hH hKT z

variable (Vs:Paper.GaugeField N)(rVs:(Paper.Lattice N×Fin 4)→List Read)
def actualCorrectedSymSharpWickExternalJan02(z:ℂ):
    ActualOldWickPrimitiveExternal432
      (actualCorrectedSymSharpWickExplicitJan02 hs s X F Ustar cutF cutC η K a rX rF rC Gin Vs rVs z):=
  let epIso:=actualCorrectedSymParticleBetweenIsoJan02 hs s X (fun _=>1) F (fun _=>1)
    Ustar (fun _=>1) cutF cutC η K a rX rX rF rF rC rC Gin (Gin.scale 0)
    ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0
  let ehIso:=actualCorrectedSymHoleBetweenIsoJan02 hs s X (fun _=>1) F (fun _=>1)
    Ustar (fun _=>1) cutF cutC η K a rX rX rF rF rC rC Gin (Gin.scale 0)
    ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0
  let f:=actualCorrectedSymWickRawExternalJan02 hs s X F Ustar cutF cutC η K a rX rF rC Gin g z
  let ep:=actualOldGroupedEndExternal432 f.particle epIso.shape
    (fun i=>actualSmoothRoot s.L i.1) (fun _ _ h=>congrArg (actualSmoothRoot s.L) h) X rX a
  let eh:=actualOldGroupedEndExternal432 f.hole ehIso.shape Prod.fst (fun _ _ h=>h) X rX a
  let p1:=actualOldHistorySymmetricProjectionExternal432 hs Vs cutF η K rVs 1 a
  ⟨f.plus,f.J,f.minus,p1,(ActualOldColorPathExternalFiber432.one _).add (p1.scale (-1)),
    f.internal,f.internalComplement,
    (actualOldHistoryFreeParticleExternal432 (M:=M) hs s X cutF rX a).add ep,
    (actualOldHistoryFreeHoleExternal432 (M:=M) hs s X cutF rX a).add eh⟩

end Step17Source.Occupied.Marked
