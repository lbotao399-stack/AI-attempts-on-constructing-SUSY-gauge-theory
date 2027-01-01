import ActualOldHistorySymLiteralCurrentProductSquare432
import ActualOldHistorySymmetricSameXExplicitWick432

/-! The actual endpoint and output graph raw-flat shapes
commute through the complete original Neumann recursion,
selected KT and true smooth-column branches. Same original
orientation, wave star before adjoint, no free replacement of
grouped labels. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo ActualOldPathShapeSquare432
noncomputable section
namespace ActualOldPathShapeSquare432
variable {I J K Read:Type}
variable {A B C D:ActualCountableColorPath (I⊕J) K Read}
variable {r:ActualOldColorPathLiftIso432 A B}{u:ActualOldColorPathLiftIso432 A C}
variable {v:ActualOldColorPathLiftIso432 B D}{f:ActualOldColorPathLiftIso432 C D}
theorem left(h:ActualOldPathShapeSquare432 r u v f):
    ActualOldPathShapeSquare432 r.left u.left v.left f.left:=
  fun i j p=>h (.inl i) j p
theorem right(h:ActualOldPathShapeSquare432 r u v f):
    ActualOldPathShapeSquare432 r.right u.right v.right f.right:=
  fun i j p=>h (.inr i) j p
end ActualOldPathShapeSquare432

variable {N M:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X X':Paper.GaugeField N)(U U':Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX:(Paper.Lattice N×Fin 4)→List Read)(rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (uG:ActualOldColorPathLiftIso432 Gin Gin')
local notation "e0"=> (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 Gin (Gin.scale 0))
local notation "e1"=> (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 Gin' (Gin'.scale 0))

theorem actualOldHistorySymResidualShapeSquare432(z ζ:ℂ):
    ActualOldPathShapeSquare432
      (actualOldHistorySymCompressionResidualBetweenIso432 hs s X X' U U' cutF cutC η K a rX rX rC rC Gin Gin' uG z z ζ ζ)
      (actualOldHistorySymCompressionResidualBetweenIso432 hs s X (fun _=>1) U (fun _=>1) cutF cutC η K a rX rX rC rC Gin (Gin.scale 0) e0 z 0 ζ ζ)
      (actualOldHistorySymCompressionResidualBetweenIso432 hs s X' (fun _=>1) U' (fun _=>1) cutF cutC η K a rX rX rC rC Gin' (Gin'.scale 0) e1 z 0 ζ ζ)
      (actualOldHistorySymCompressionResidualBetweenIso432 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rX rC rC (Gin.scale 0) (Gin'.scale 0) (uG.scale 0 0) 0 0 ζ ζ):=
  actualOldHistorySymLiteralCurrentProductSquare432 hs s X X' U U' cutF cutC η K a rX rC Gin Gin' uG z ζ

theorem actualOldHistorySymResolventShapeSquare432(z ζ:ℂ):
    ActualOldPathShapeSquare432
      (actualOldHistorySymCompressionResolventBetweenIso432 hs s X X' U U' cutF cutC η K a rX rX rC rC Gin Gin' uG z z ζ ζ)
      (actualOldHistorySymCompressionResolventBetweenIso432 hs s X (fun _=>1) U (fun _=>1) cutF cutC η K a rX rX rC rC Gin (Gin.scale 0) e0 z 0 ζ ζ)
      (actualOldHistorySymCompressionResolventBetweenIso432 hs s X' (fun _=>1) U' (fun _=>1) cutF cutC η K a rX rX rC rC Gin' (Gin'.scale 0) e1 z 0 ζ ζ)
      (actualOldHistorySymCompressionResolventBetweenIso432 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rX rC rC (Gin.scale 0) (Gin'.scale 0) (uG.scale 0 0) 0 0 ζ ζ):=by
  let GA:=fun V W:Paper.GaugeField N=>
    (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryCellCorrectorBank432 (M:=M) hs s ζ V cutF rX a)
        (actualOldHistoryCellCorrectorBank432 hs s ζ W cutF rX a))
  have hA:ActualOldPathShapeSquare432 (GA X X') (GA X (fun _=>1)) (GA X' (fun _=>1))
      (GA (fun _=>1) (fun _=>1)):=by intro i j p;rfl
  have hE:=actualOldHistorySymResidualShapeSquare432 hs s X X' U U' cutF cutC η K a rX rC Gin Gin' uG z ζ
  exact mul hA (series (fun n=>pow hE n) (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1))

theorem actualOldHistorySymKTShapeSquare432(z:ℂ):
    ActualOldPathShapeSquare432
      (actualOldHistorySymKTBetweenIso432 hs s X X' U U' cutF cutC η K a rX rX rC rC Gin Gin' uG z z)
      (actualOldHistorySymKTBetweenIso432 hs s X (fun _=>1) U (fun _=>1) cutF cutC η K a rX rX rC rC Gin (Gin.scale 0) e0 z 0)
      (actualOldHistorySymKTBetweenIso432 hs s X' (fun _=>1) U' (fun _=>1) cutF cutC η K a rX rX rC rC Gin' (Gin'.scale 0) e1 z 0)
      (actualOldHistorySymKTBetweenIso432 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rX rC rC (Gin.scale 0) (Gin'.scale 0) (uG.scale 0 0) 0 0):=by
  let GS:=fun V W:Paper.GaugeField N=>
    (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryCurrentS432 s V cutF a rX)
        (actualOldHistoryCurrentS432 s W cutF a rX))
  have hS:ActualOldPathShapeSquare432 (GS X X') (GS X (fun _=>1)) (GS X' (fun _=>1))
      (GS (fun _=>1) (fun _=>1)):=by intro i j p;rfl
  have hG:ActualOldPathShapeSquare432 uG e0 e1 (uG.scale 0 0):=by intro i j p;rfl
  have hP:=actualOldHistorySymmetricProjectionShapeSquare432 hs X X' (fun _=>1) (fun _=>1) cutF η K a rX 1
  have hH:=actualOldHistorySymmetricProjectionShapeSquare432 (hs++[s]) U U' (fun _=>1) (fun _=>1) cutC η K a rC s.L
  have hA:=actualOldHistorySymResolventShapeSquare432 hs s X X' U U' cutF cutC η K a rX rC Gin Gin' uG z 0
  exact KT hS hP (add (refl _) (stationaryC hG hP)) hH hA z z 0 0

theorem actualOldHistorySymParticleShapeSquare432(z:ℂ):
    ActualOldPathShapeSquare432
      (actualOldHistorySymParticleBetweenIso432 hs s X X' U U' cutF cutC η K a rX rX rC rC Gin Gin' uG z z)
      (actualOldHistorySymParticleBetweenIso432 hs s X (fun _=>1) U (fun _=>1) cutF cutC η K a rX rX rC rC Gin (Gin.scale 0) e0 z 0)
      (actualOldHistorySymParticleBetweenIso432 hs s X' (fun _=>1) U' (fun _=>1) cutF cutC η K a rX rX rC rC Gin' (Gin'.scale 0) e1 z 0)
      (actualOldHistorySymParticleBetweenIso432 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rX rC rC (Gin.scale 0) (Gin'.scale 0) (uG.scale 0 0) 0 0):=by
  let GS:=fun V W:Paper.GaugeField N=>
    (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryCurrentS432 s V cutF a rX)
        (actualOldHistoryCurrentS432 s W cutF a rX))
  have hS:ActualOldPathShapeSquare432 (GS X X') (GS X (fun _=>1)) (GS X' (fun _=>1))
      (GS (fun _=>1) (fun _=>1)):=by intro i j p;rfl
  have hKT:=actualOldHistorySymKTShapeSquare432 hs s X X' U U' cutF cutC η K a rX rC Gin Gin' uG z
  exact mul (right hKT) (AF hS z z 0 0)

theorem actualOldHistorySymHoleShapeSquare432(z:ℂ):
    ActualOldPathShapeSquare432
      (actualOldHistorySymHoleBetweenIso432 hs s X X' U U' cutF cutC η K a rX rX rC rC Gin Gin' uG z z)
      (actualOldHistorySymHoleBetweenIso432 hs s X (fun _=>1) U (fun _=>1) cutF cutC η K a rX rX rC rC Gin (Gin.scale 0) e0 z 0)
      (actualOldHistorySymHoleBetweenIso432 hs s X' (fun _=>1) U' (fun _=>1) cutF cutC η K a rX rX rC rC Gin' (Gin'.scale 0) e1 z 0)
      (actualOldHistorySymHoleBetweenIso432 hs s (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1) cutF cutC η K a rX rX rC rC (Gin.scale 0) (Gin'.scale 0) (uG.scale 0 0) 0 0):=by
  let GS:=fun V W:Paper.GaugeField N=>
    (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
      ActualOldColorPathLiftIso432 (actualOldHistoryCurrentS432 s V cutF a rX)
        (actualOldHistoryCurrentS432 s W cutF a rX))
  have hS:ActualOldPathShapeSquare432 (GS X X') (GS X (fun _=>1)) (GS X' (fun _=>1))
      (GS (fun _=>1) (fun _=>1)):=by intro i j p;rfl
  have hKT:=actualOldHistorySymKTShapeSquare432 hs s X X' U U' cutF cutC η K a rX rC Gin Gin' uG z
  have hG:ActualOldPathShapeSquare432 uG e0 e1 (uG.scale 0 0):=by intro i j p;rfl
  have hP:=actualOldHistorySymmetricProjectionShapeSquare432 hs X X' (fun _=>1) (fun _=>1) cutF η K a rX 1
  have hH:=actualOldHistorySymmetricProjectionShapeSquare432 (hs++[s]) U U' (fun _=>1) (fun _=>1) cutC η K a rC s.L
  exact mul (mul (mul (add (refl _) (stationaryC hG hP)) (left hKT)) (AG hS z z 0 0)) hH

end
end Step17Source.Occupied.Marked
