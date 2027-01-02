import ActualCorrectedSymWickReadLiftIsoJan02

/-! Corrected split Fsigma and X, same literal original symmetric per-label read and shape algebra. Native replay pending. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualCountablePathReadAgreement432
noncomputable section
variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X' Y Y' Vs Vs':Paper.GaugeField N)(U U':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rY rVs:(Paper.Lattice N×Fin 4)→List Read)(rC:(Paper.Lattice M×Fin 4)→List Read)
variable (hx:∀e,(∀b∈rX e,agree b)→X e=X' e)
variable (hy:∀e,(∀b∈rY e,agree b)→Y e=Y' e)
variable (hvs:∀e,(∀b∈rVs e,agree b)→Vs e=Vs' e)
variable (hu:∀e,(∀b∈rC e,agree b)→U e=U' e)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (hGin:ActualCountablePathReadAgreement432 Gin Gin' agree)
local notation "e0"=> (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 Gin (Gin.scale 0))
local notation "e1"=> (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 Gin' (Gin'.scale 0))
local notation "raw" z=>actualCorrectedSymActualRawWickReadJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC hx hy hu Gin Gin' hGin z
local notation "W0"=>actualCorrectedSymWickRawExplicitJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rY rC (Gin.scale 0) 0
local notation "W0'"=>actualCorrectedSymWickRawExplicitJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rY rC (Gin'.scale 0) 0
def actualCorrectedSymActualFlatWickReadJan02:ActualPhysicalWickReadAgreement432 W0 W0' (fun _=>True):=
  actualCorrectedSymActualRawWickReadJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rY rC (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl) (Gin.scale 0) (Gin'.scale 0)
      (actualOldHistoryFlatStationaryAgreement432 Gin Gin' hGin) 0

local notation "flat"=>actualCorrectedSymActualFlatWickReadJan02 hs s cutF cutC η K a rX rY rC Gin Gin' hGin

theorem actualCorrectedSymSharpParticleFlatCoefficientJan02(z:ℂ):
    let u:=actualCorrectedSymParticleBetweenIsoJan02 hs s X (fun _=>1) Y (fun _=>1) U (fun _=>1) cutF cutC η K a
      rX rX rY rY rC rC Gin (Gin.scale 0) e0 z 0
    let v:=actualCorrectedSymParticleBetweenIsoJan02 hs s X' (fun _=>1) Y' (fun _=>1) U' (fun _=>1) cutF cutC η K a
      rX rX rY rY rC rC Gin' (Gin'.scale 0) e1 z 0
    ∀i j p,W0.Ep.coeff i j (u.shape i j p)=
      W0'.Ep.coeff i j (v.shape i j ((raw z).Ep.shape i j p)):=by
  dsimp only
  intro i j p
  have hR:=actualCorrectedSymParticleReadLiftIsoJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC hx hy hu
    Gin Gin' hGin z
  have hF:=actualCorrectedSymParticleReadLiftIsoJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rY rC (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
    (Gin.scale 0) (Gin'.scale 0) (actualOldHistoryFlatStationaryAgreement432 Gin Gin' hGin) 0
  have hSq:=actualCorrectedSymParticleShapeSquareJan02 hs s X X' Y Y' U U' cutF cutC η K a
    rX rY rC Gin Gin' hGin.liftIso z i j p
  have hsquare:(flat.Ep).shape i j
      ((actualCorrectedSymParticleBetweenIsoJan02 hs s X (fun _=>1) Y (fun _=>1) U (fun _=>1) cutF cutC η K a
        rX rX rY rY rC rC Gin (Gin.scale 0) e0 z 0).shape i j p)=
      (actualCorrectedSymParticleBetweenIsoJan02 hs s X' (fun _=>1) Y' (fun _=>1) U' (fun _=>1) cutF cutC η K a
        rX rX rY rY rC rC Gin' (Gin'.scale 0) e1 z 0).shape i j ((raw z).Ep.shape i j p):=by
    change flat.Ep.liftIso.shape i j _=_ ((raw z).Ep.liftIso.shape i j p)
    rw [hR]
    unfold actualCorrectedSymActualFlatWickReadJan02
    rw [hF]
    exact hSq
  rw [←hsquare]
  exact flat.Ep.coefficient i j _ (fun _ _=>trivial)

theorem actualCorrectedSymSharpHoleFlatCoefficientJan02(z:ℂ):
    let u:=actualCorrectedSymHoleBetweenIsoJan02 hs s X (fun _=>1) Y (fun _=>1) U (fun _=>1) cutF cutC η K a
      rX rX rY rY rC rC Gin (Gin.scale 0) e0 z 0
    let v:=actualCorrectedSymHoleBetweenIsoJan02 hs s X' (fun _=>1) Y' (fun _=>1) U' (fun _=>1) cutF cutC η K a
      rX rX rY rY rC rC Gin' (Gin'.scale 0) e1 z 0
    ∀i j p,W0.Eh.coeff i j (u.shape i j p)=
      W0'.Eh.coeff i j (v.shape i j ((raw z).Eh.shape i j p)):=by
  dsimp only
  intro i j p
  have hR:=actualCorrectedSymHoleReadLiftIsoJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC hx hy hu
    Gin Gin' hGin z
  have hF:=actualCorrectedSymHoleReadLiftIsoJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rY rC (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
    (Gin.scale 0) (Gin'.scale 0) (actualOldHistoryFlatStationaryAgreement432 Gin Gin' hGin) 0
  have hSq:=actualCorrectedSymHoleShapeSquareJan02 hs s X X' Y Y' U U' cutF cutC η K a
    rX rY rC Gin Gin' hGin.liftIso z i j p
  have hsquare:(flat.Eh).shape i j
      ((actualCorrectedSymHoleBetweenIsoJan02 hs s X (fun _=>1) Y (fun _=>1) U (fun _=>1) cutF cutC η K a
        rX rX rY rY rC rC Gin (Gin.scale 0) e0 z 0).shape i j p)=
      (actualCorrectedSymHoleBetweenIsoJan02 hs s X' (fun _=>1) Y' (fun _=>1) U' (fun _=>1) cutF cutC η K a
        rX rX rY rY rC rC Gin' (Gin'.scale 0) e1 z 0).shape i j ((raw z).Eh.shape i j p):=by
    change flat.Eh.liftIso.shape i j _=_ ((raw z).Eh.liftIso.shape i j p)
    rw [hR]
    unfold actualCorrectedSymActualFlatWickReadJan02
    rw [hF]
    exact hSq
  rw [←hsquare]
  exact flat.Eh.coefficient i j _ (fun _ _=>trivial)

def actualCorrectedSymActualSharpWickReadJan02(z:ℂ):
    ActualPhysicalWickReadAgreement432
      (actualCorrectedSymSharpWickExplicitJan02 hs s X Y U cutF cutC η K a rX rY rC Gin Vs rVs z)
      (actualCorrectedSymSharpWickExplicitJan02 hs s X' Y' U' cutF cutC η K a rX rY rC Gin' Vs' rVs z) agree:=
  actualCorrectedSymLiteralSharpWickAgreementJan02 hs s X X' Y Y' Vs Vs' U U' cutF cutC η K a
    rX rY rVs rC hx hvs Gin Gin' z (raw z)
    (actualCorrectedSymSharpParticleFlatCoefficientJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC hx hy hu Gin Gin' hGin z)
    (actualCorrectedSymSharpHoleFlatCoefficientJan02 hs s X X' Y Y' U U' cutF cutC η K a rX rY rC hx hy hu Gin Gin' hGin z)

end Step17Source.Occupied.Marked
