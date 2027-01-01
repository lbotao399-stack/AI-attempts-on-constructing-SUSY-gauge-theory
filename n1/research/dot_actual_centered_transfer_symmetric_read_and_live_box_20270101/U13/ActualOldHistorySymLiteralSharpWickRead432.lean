import ActualOldHistorySymLiteralWickReadLiftIso432

/-! Actual final selected nine-bank symmetric Wick read
relation. Flat endpoint comparison is derived from the
literal zero-wave, zero-stationary coefficient shape square,
not from an arbitrary hEp/hEh or from the signed sum.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualCountablePathReadAgreement432
noncomputable section
variable {N M:ℕ+}{Read:Type}{agree:Read→Prop}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X' Vs Vs':Paper.GaugeField N)(U U':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rVs:(Paper.Lattice N×Fin 4)→List Read)(rC:(Paper.Lattice M×Fin 4)→List Read)
variable (hx:∀e,(∀b∈rX e,agree b)→X e=X' e)
variable (hvs:∀e,(∀b∈rVs e,agree b)→Vs e=Vs' e)
variable (hu:∀e,(∀b∈rC e,agree b)→U e=U' e)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (hGin:ActualCountablePathReadAgreement432 Gin Gin' agree)
local notation "e0"=> (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 Gin (Gin.scale 0))
local notation "e1"=> (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 Gin' (Gin'.scale 0))
local notation "raw" z=>actualOldHistorySymActualRawWickRead432 hs s X X' U U' cutF cutC η K a rX rC hx hu Gin Gin' hGin z
local notation "W0"=>actualOldHistorySymWickRawExplicit432 hs s (fun _=>1) (fun _=>1) cutF cutC η K a rX rC (Gin.scale 0) 0
local notation "W0'"=>actualOldHistorySymWickRawExplicit432 hs s (fun _=>1) (fun _=>1) cutF cutC η K a rX rC (Gin'.scale 0) 0
def actualOldHistorySymActualFlatWickRead432:ActualPhysicalWickReadAgreement432 W0 W0' (fun _=>True):=
  actualOldHistorySymActualRawWickRead432 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1)
      cutF cutC η K a rX rC (fun _ _=>rfl) (fun _ _=>rfl) (Gin.scale 0) (Gin'.scale 0)
      (actualOldHistoryFlatStationaryAgreement432 Gin Gin' hGin) 0

local notation "flat"=>actualOldHistorySymActualFlatWickRead432 hs s cutF cutC η K a rX rC Gin Gin' hGin

theorem actualOldHistorySymSharpParticleFlatCoefficient432(z:ℂ):
    let u:=actualOldHistorySymParticleBetweenIso432 hs s X (fun _=>1) U (fun _=>1) cutF cutC η K a
      rX rX rC rC Gin (Gin.scale 0) e0 z 0
    let v:=actualOldHistorySymParticleBetweenIso432 hs s X' (fun _=>1) U' (fun _=>1) cutF cutC η K a
      rX rX rC rC Gin' (Gin'.scale 0) e1 z 0
    ∀i j p,W0.Ep.coeff i j (u.shape i j p)=
      W0'.Ep.coeff i j (v.shape i j ((raw z).Ep.shape i j p)):=by
  dsimp only
  intro i j p
  have hR:=actualOldHistorySymParticleReadLiftIso432 hs s X X' U U' cutF cutC η K a rX rC hx hu
    Gin Gin' hGin z
  have hF:=actualOldHistorySymParticleReadLiftIso432 hs s (fun _=>1) (fun _=>1)
    (fun _=>1) (fun _=>1) cutF cutC η K a rX rC (fun _ _=>rfl) (fun _ _=>rfl)
    (Gin.scale 0) (Gin'.scale 0) (actualOldHistoryFlatStationaryAgreement432 Gin Gin' hGin) 0
  have hSq:=actualOldHistorySymParticleShapeSquare432 hs s X X' U U' cutF cutC η K a
    rX rC Gin Gin' hGin.liftIso z i j p
  have hsquare:(flat.Ep).shape i j
      ((actualOldHistorySymParticleBetweenIso432 hs s X (fun _=>1) U (fun _=>1) cutF cutC η K a
        rX rX rC rC Gin (Gin.scale 0) e0 z 0).shape i j p)=
      (actualOldHistorySymParticleBetweenIso432 hs s X' (fun _=>1) U' (fun _=>1) cutF cutC η K a
        rX rX rC rC Gin' (Gin'.scale 0) e1 z 0).shape i j ((raw z).Ep.shape i j p):=by
    change flat.Ep.liftIso.shape i j _=_ ((raw z).Ep.liftIso.shape i j p)
    rw [hR]
    unfold actualOldHistorySymActualFlatWickRead432
    rw [hF]
    exact hSq
  rw [←hsquare]
  exact flat.Ep.coefficient i j _ (fun _ _=>trivial)

theorem actualOldHistorySymSharpHoleFlatCoefficient432(z:ℂ):
    let u:=actualOldHistorySymHoleBetweenIso432 hs s X (fun _=>1) U (fun _=>1) cutF cutC η K a
      rX rX rC rC Gin (Gin.scale 0) e0 z 0
    let v:=actualOldHistorySymHoleBetweenIso432 hs s X' (fun _=>1) U' (fun _=>1) cutF cutC η K a
      rX rX rC rC Gin' (Gin'.scale 0) e1 z 0
    ∀i j p,W0.Eh.coeff i j (u.shape i j p)=
      W0'.Eh.coeff i j (v.shape i j ((raw z).Eh.shape i j p)):=by
  dsimp only
  intro i j p
  have hR:=actualOldHistorySymHoleReadLiftIso432 hs s X X' U U' cutF cutC η K a rX rC hx hu
    Gin Gin' hGin z
  have hF:=actualOldHistorySymHoleReadLiftIso432 hs s (fun _=>1) (fun _=>1)
    (fun _=>1) (fun _=>1) cutF cutC η K a rX rC (fun _ _=>rfl) (fun _ _=>rfl)
    (Gin.scale 0) (Gin'.scale 0) (actualOldHistoryFlatStationaryAgreement432 Gin Gin' hGin) 0
  have hSq:=actualOldHistorySymHoleShapeSquare432 hs s X X' U U' cutF cutC η K a
    rX rC Gin Gin' hGin.liftIso z i j p
  have hsquare:(flat.Eh).shape i j
      ((actualOldHistorySymHoleBetweenIso432 hs s X (fun _=>1) U (fun _=>1) cutF cutC η K a
        rX rX rC rC Gin (Gin.scale 0) e0 z 0).shape i j p)=
      (actualOldHistorySymHoleBetweenIso432 hs s X' (fun _=>1) U' (fun _=>1) cutF cutC η K a
        rX rX rC rC Gin' (Gin'.scale 0) e1 z 0).shape i j ((raw z).Eh.shape i j p):=by
    change flat.Eh.liftIso.shape i j _=_ ((raw z).Eh.liftIso.shape i j p)
    rw [hR]
    unfold actualOldHistorySymActualFlatWickRead432
    rw [hF]
    exact hSq
  rw [←hsquare]
  exact flat.Eh.coefficient i j _ (fun _ _=>trivial)

def actualOldHistorySymActualSharpWickRead432(z:ℂ):
    ActualPhysicalWickReadAgreement432
      (actualOldHistorySymSharpWickExplicit432 hs s X Vs U cutF cutC η K a rX rVs rC Gin z)
      (actualOldHistorySymSharpWickExplicit432 hs s X' Vs' U' cutF cutC η K a rX rVs rC Gin' z) agree:=
  actualOldHistorySymLiteralSharpWickAgreement432 hs s X X' Vs Vs' U U' cutF cutC η K a
    rX rVs rC hx hvs Gin Gin' z (raw z)
    (actualOldHistorySymSharpParticleFlatCoefficient432 hs s X X' U U' cutF cutC η K a rX rC hx hu Gin Gin' hGin z)
    (actualOldHistorySymSharpHoleFlatCoefficient432 hs s X X' U U' cutF cutC η K a rX rC hx hu Gin Gin' hGin z)

end Step17Source.Occupied.Marked
