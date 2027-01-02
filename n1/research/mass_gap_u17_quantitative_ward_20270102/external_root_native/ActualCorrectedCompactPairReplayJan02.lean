import ActualCorrectedCompactPriceAgreeJan02
import ActualCorrectedSymWickShapeSquareJan02

/-! Exact same-stage grouped compact price replay through the
existing corrected raw/flat commuting squares. Native source
candidate. The underlying compact full-factory leaf prices
are independent of physical values on their mapped labels. -/
namespace Step17Source.Occupied.Marked
noncomputable section
open Step17Source.Occupied.HardTwo
open ActualColorLabelMajorantJan02
open XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix Matrix.Norms.L2Operator
variable {N M:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X' F F':Paper.GaugeField N)(W W':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rF:(Paper.Lattice N×Fin 4)→List Read)(rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (uG:ActualOldColorPathLiftIso432 Gin Gin')
local notation "Z" z=>actualCorrectedSymPairedCompressionExplicitIsoJan02
  hs s X F W cutF cutC η K a rX rF rC Gin z 0
local notation "Z'" z=>actualCorrectedSymPairedCompressionExplicitIsoJan02
  hs s X' F' W' cutF cutC η K a rX rF rC Gin' z 0
local notation "uRaw" z=>actualCorrectedSymCurrentProductIsoJan02 hs s X X' F F' W W'
  cutF cutC η K a rX rX rF rF rC rC Gin Gin' uG z z 0 0
local notation "uFlat"=>actualCorrectedSymCurrentProductIsoJan02 hs s
  (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1)
  cutF cutC η K a rX rX rF rF rC rC (Gin.scale 0) (Gin'.scale 0) (uG.scale 0 0) 0 0 0 0

theorem actualCorrectedResidualCompactPairReplayJan02 (z:ℂ)
    (p:ActualColorLabelMajorantJan02 (Z z).raw)(p':ActualColorLabelMajorantJan02 (Z' z).raw)
    (q:ActualColorLabelMajorantJan02 (Z z).flat)(q':ActualColorLabelMajorantJan02 (Z' z).flat)
    (hp:PriceAgree (uRaw z) p p')(hq:PriceAgree uFlat q q'):
    PriceAgree
      (actualCorrectedSymCompressionResidualBetweenIsoJan02 hs s X X' F F' W W'
        cutF cutC η K a rX rX rF rF rC rC Gin Gin' uG z z 0 0)
      (actualCompressionResidualUniversalMajorantJan02 (Z z) s.L X rX a p q
        (fun _ _ _=>le_of_eq (actualPaperAdjointOpNormJan02 _)))
      (actualCompressionResidualUniversalMajorantJan02 (Z' z) s.L X' rX a p' q'
        (fun _ _ _=>le_of_eq (actualPaperAdjointOpNormJan02 _))):=by
  intro i j x
  exact priceAgree_groupedPairSum (uRaw z) uFlat (Z z).shape (Z' z).shape hp hq
    (fun i j p=>(actualCorrectedSymResidualShapeSquareJan02 hs s X X' F F' W W'
      cutF cutC η K a rX rF rC Gin Gin' uG z 0 i j p).symm) i j x

local notation "raw" z=>actualCorrectedSymWickRawExplicitJan02 hs s X F W cutF cutC η K a rX rF rC Gin z
local notation "raw'" z=>actualCorrectedSymWickRawExplicitJan02 hs s X' F' W' cutF cutC η K a rX rF rC Gin' z
local notation "flat"=>actualCorrectedSymWickRawExplicitJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1)
  cutF cutC η K a rX rF rC (Gin.scale 0) 0
local notation "flat'"=>actualCorrectedSymWickRawExplicitJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1)
  cutF cutC η K a rX rF rC (Gin'.scale 0) 0
local notation "rawEp" z=>actualCorrectedSymParticleBetweenIsoJan02 hs s X X' F F' W W'
  cutF cutC η K a rX rX rF rF rC rC Gin Gin' uG z z
local notation "rawEh" z=>actualCorrectedSymHoleBetweenIsoJan02 hs s X X' F F' W W'
  cutF cutC η K a rX rX rF rF rC rC Gin Gin' uG z z
local notation "pairEp" z=>actualCorrectedSymParticleBetweenIsoJan02 hs s X (fun _=>1) F (fun _=>1) W (fun _=>1)
  cutF cutC η K a rX rX rF rF rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0
local notation "pairEp'" z=>actualCorrectedSymParticleBetweenIsoJan02 hs s X' (fun _=>1) F' (fun _=>1) W' (fun _=>1)
  cutF cutC η K a rX rX rF rF rC rC Gin' (Gin'.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0
local notation "pairEh" z=>actualCorrectedSymHoleBetweenIsoJan02 hs s X (fun _=>1) F (fun _=>1) W (fun _=>1)
  cutF cutC η K a rX rX rF rF rC rC Gin (Gin.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0
local notation "pairEh'" z=>actualCorrectedSymHoleBetweenIsoJan02 hs s X' (fun _=>1) F' (fun _=>1) W' (fun _=>1)
  cutF cutC η K a rX rX rF rF rC rC Gin' (Gin'.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0
local notation "flatEp"=>actualCorrectedSymParticleBetweenIsoJan02 hs s
  (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1)
  cutF cutC η K a rX rX rF rF rC rC (Gin.scale 0) (Gin'.scale 0) (uG.scale 0 0) 0 0
local notation "flatEh"=>actualCorrectedSymHoleBetweenIsoJan02 hs s
  (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1)
  cutF cutC η K a rX rX rF rF rC rC (Gin.scale 0) (Gin'.scale 0) (uG.scale 0 0) 0 0

theorem actualCorrectedParticleCompactPairReplayJan02(z:ℂ)
    (p:ActualColorLabelMajorantJan02 (raw z).Ep)(p':ActualColorLabelMajorantJan02 (raw' z).Ep)
    (q:ActualColorLabelMajorantJan02 flat.Ep)(q':ActualColorLabelMajorantJan02 flat'.Ep)
    (hp:PriceAgree (rawEp z) p p')(hq:PriceAgree flatEp q q')
    (i:SpinSite M)(j:SpinSite N)(x:(raw z).Ep.Path i j):
    (actualGroupedEndUniversalMajorantJan02 (raw z).Ep flat.Ep (pairEp z).shape
      (fun i=>actualSmoothRoot s.L i.1) X rX a p q (fun _ _ _=>le_of_eq (actualPaperAdjointOpNormJan02 _))).price i j x=
    (actualGroupedEndUniversalMajorantJan02 (raw' z).Ep flat'.Ep (pairEp' z).shape
      (fun i=>actualSmoothRoot s.L i.1) X' rX a p' q' (fun _ _ _=>le_of_eq (actualPaperAdjointOpNormJan02 _))).price
      i j ((rawEp z).shape i j x) :=
  priceAgree_groupedPairSum (rawEp z) flatEp (pairEp z).shape (pairEp' z).shape hp hq
    (fun i j p=>(actualCorrectedSymParticleShapeSquareJan02 hs s X X' F F' W W'
      cutF cutC η K a rX rF rC Gin Gin' uG z i j p).symm) i j x

theorem actualCorrectedHoleCompactPairReplayJan02(z:ℂ)
    (p:ActualColorLabelMajorantJan02 (raw z).Eh)(p':ActualColorLabelMajorantJan02 (raw' z).Eh)
    (q:ActualColorLabelMajorantJan02 flat.Eh)(q':ActualColorLabelMajorantJan02 flat'.Eh)
    (hp:PriceAgree (rawEh z) p p')(hq:PriceAgree flatEh q q')
    (i:SpinSite N)(j:SpinSite M)(x:(raw z).Eh.Path i j):
    (actualGroupedEndUniversalMajorantJan02 (raw z).Eh flat.Eh (pairEh z).shape
      Prod.fst X rX a p q (fun _ _ _=>le_of_eq (actualPaperAdjointOpNormJan02 _))).price i j x=
    (actualGroupedEndUniversalMajorantJan02 (raw' z).Eh flat'.Eh (pairEh' z).shape
      Prod.fst X' rX a p' q' (fun _ _ _=>le_of_eq (actualPaperAdjointOpNormJan02 _))).price
      i j ((rawEh z).shape i j x) :=
  priceAgree_groupedPairSum (rawEh z) flatEh (pairEh z).shape (pairEh' z).shape hp hq
    (fun i j p=>(actualCorrectedSymHoleShapeSquareJan02 hs s X X' F F' W W'
      cutF cutC η K a rX rF rC Gin Gin' uG z i j p).symm) i j x

end
end Step17Source.Occupied.Marked
