import ActualCrossPrimarySignReadMetadataJan02
import ActualCorrectedSymmetricWickJan02
import ActualCorrectedSymWickShapeSquareJan02

/-! Exact original corrected compression path read metadata,
same physical X,F,Ustar and fitted wave. Preserve actual
paired flat path and extra canonical transport, including AP
convention (no second AP factor). Source-only candidate. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section

namespace ActualOldColorPathLiftIso432
variable {I J K Read:Type}
theorem numerical_row {A A':ActualCountableColorPath I K Read}
    {B B':ActualCountableColorPath J K Read}
    (u:ActualOldColorPathLiftIso432 A A')(v:ActualOldColorPathLiftIso432 B B')
    (hu:u.SameNumerical)(hv:v.SameNumerical):(u.row v).SameNumerical:=by
  intro i j p
  cases i with
  | inl i=>exact hu i j p
  | inr i=>exact hv i j p
theorem numerical_left {A B:ActualCountableColorPath (I⊕J) K Read}
    (u:ActualOldColorPathLiftIso432 A B)(hu:u.SameNumerical):
    u.left.SameNumerical:=fun i j p=>hu (.inl i) j p
theorem numerical_right {A B:ActualCountableColorPath (I⊕J) K Read}
    (u:ActualOldColorPathLiftIso432 A B)(hu:u.SameNumerical):
    u.right.SameNumerical:=fun i j p=>hu (.inr i) j p
variable {N M:ℕ+}
theorem numerical_AF {A B:ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
    (u:ActualOldColorPathLiftIso432 A B)(hu:u.SameNumerical)(z:ℂ):
    (u.AF z z).SameNumerical:=by
  intro i j p
  cases i with
  | inl q=>rfl
  | inr q=>apply congrArg (_ • ·);exact numerical_adj u hu q.val j p
theorem numerical_AG {A B:ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
    (u:ActualOldColorPathLiftIso432 A B)(hu:u.SameNumerical)(z:ℂ):
    (u.AG z z).SameNumerical:=by
  intro i j p
  cases i with
  | inl q=>apply congrArg (_ • ·);exact hu q.val j p
  | inr q=>rfl

theorem numerical_stationaryC {G G' P P':ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    (g:ActualOldColorPathLiftIso432 G G')(p:ActualOldColorPathLiftIso432 P P')
    (hg:g.SameNumerical)(hp:p.SameNumerical):(g.stationaryC p).SameNumerical:=
  numerical_mul _ _ (numerical_mul _ _ (numerical_add _ _ (numerical_refl _)
    (numerical_scale p hp (-1))) hg) hp

variable {S S':ActualCountableColorPath (SpinSite N) (SpinSite M) Read}
    {P P' B B':ActualCountableColorPath (SpinSite N) (SpinSite N) Read}
    {H H':ActualCountableColorPath (SpinSite M) (SpinSite M) Read}
    {A A':ActualCountableColorPath (SpinCompression N M) (SpinCompression N M) Read}
variable (uS:ActualOldColorPathLiftIso432 S S')(uP:ActualOldColorPathLiftIso432 P P')
    (uB:ActualOldColorPathLiftIso432 B B')(uH:ActualOldColorPathLiftIso432 H H')
    (uA:ActualOldColorPathLiftIso432 A A')
variable (hS:uS.SameNumerical)(hP:uP.SameNumerical)(hB:uB.SameNumerical)
    (hH:uH.SameNumerical)(hA:uA.SameNumerical)
theorem numerical_gram(z:ℂ):(gram uS uP uB uH z z).SameNumerical:=by
  unfold gram
  exact numerical_add _ _
    (numerical_mul _ _ (numerical_mul _ _ (numerical_mul _ _ (numerical_AF uS hS z) hB) hP)
      (numerical_adj _ (numerical_mul _ _ (numerical_AF uS hS (star z)) hB)))
    (numerical_mul _ _ (numerical_mul _ _ (numerical_AG uS hS z)
      (numerical_add _ _ (numerical_refl _) (numerical_scale uH hH (-1))))
      (numerical_adj _ (numerical_AG uS hS (star z))))

theorem numerical_product(z ζ:ℂ):(compressionProduct uS uP uB uH uA z z ζ ζ).SameNumerical:=
  numerical_mul _ _ (numerical_add _ _ (numerical_gram uS uP uB uH hS hP hB hH z)
    (numerical_scale _ (numerical_refl _) (-ζ))) hA

theorem numerical_KT(z:ℂ):(KT uS uP uB uH uA z z).SameNumerical:=
  numerical_row _ _
    (numerical_mul _ _ (numerical_mul _ _ hP
      (numerical_adj _ (numerical_mul _ _ (numerical_AF uS hS (star z)) hB))) hA)
    (numerical_mul _ _ (numerical_mul _ _ (numerical_add _ _ (numerical_refl _)
      (numerical_scale uH hH (-1))) (numerical_adj _ (numerical_AG uS hS (star z)))) hA)
end ActualOldColorPathLiftIso432

open ActualOldColorPathLiftIso432 ActualOldPathShapeSquare432
variable {N M:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X F:Paper.GaugeField N)(U:Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rX' rF rF':(Paper.Lattice N×Fin 4)→List Read)
variable (rC rC':(Paper.Lattice M×Fin 4)→List Read)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (uG:ActualOldColorPathLiftIso432 Gin Gin')(hG:uG.SameNumerical)

local notation "ProdIso" z ζ=>actualCorrectedSymCurrentProductIsoJan02 hs s X X F F U U
  cutF cutC η K a rX rX' rF rF' rC rC' Gin Gin' uG z z ζ ζ
local notation "ResIso" z ζ=>actualCorrectedSymCompressionResidualBetweenIsoJan02 hs s X X F F U U
  cutF cutC η K a rX rX' rF rF' rC rC' Gin Gin' uG z z ζ ζ
local notation "InvIso" z ζ=>actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X X F F U U
  cutF cutC η K a rX rX' rF rF' rC rC' Gin Gin' uG z z ζ ζ
local notation "KTIso" z=>actualCorrectedSymKTBetweenIsoJan02 hs s X X F F U U
  cutF cutC η K a rX rX' rF rF' rC rC' Gin Gin' uG z z

/-- Actual physical raw product with metadata changed only. The
corrector carries same genuine cell Fourier read and same
endpoint transport; no approximation or change of z, ζ. -/
theorem actualCompressionProductReadMetadataJan02(z ζ:ℂ):
    (ProdIso z ζ).SameNumerical:=by
  unfold actualCorrectedSymCurrentProductIsoJan02
  apply numerical_product
  · intro i j p;rfl
  · exact actualHistoryProjectionReadMetadataJan02 hs F cutF η K a rF rF' 1
  · exact numerical_add _ _ (numerical_refl _) (numerical_stationaryC uG _ hG
      (actualHistoryProjectionReadMetadataJan02 hs F cutF η K a rF rF' 1))
  · exact actualHistoryProjectionReadMetadataJan02 (hs++[s]) U cutC η K a rC rC' s.L
  · intro i j p;rfl

/-- The actual raw/flat square with the two actual read maps.
Both flat states keep original Gin labels with zero value.
This gives the shape identity needed by residual subtraction. -/
theorem actualCompressionMetadataFlatSquareJan02(z ζ:ℂ):
    ActualOldPathShapeSquare432 (ProdIso z ζ)
      (actualCorrectedSymCurrentProductIsoJan02 hs s X (fun _=>1) F (fun _=>1) U (fun _=>1)
        cutF cutC η K a rX rX rF rF rC rC Gin (Gin.scale 0)
        ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0 ζ ζ)
      (actualCorrectedSymCurrentProductIsoJan02 hs s X (fun _=>1) F (fun _=>1) U (fun _=>1)
        cutF cutC η K a rX' rX' rF' rF' rC' rC' Gin' (Gin'.scale 0)
        ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z 0 ζ ζ)
      (actualCorrectedSymCurrentProductIsoJan02 hs s (fun _=>1) (fun _=>1)
        (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1)
        cutF cutC η K a rX rX' rF rF' rC rC' (Gin.scale 0) (Gin'.scale 0)
        (uG.scale 0 0) 0 0 ζ ζ):=by
  unfold actualCorrectedSymCurrentProductIsoJan02
  apply compressionProduct
  · intro i j p;rfl
  · exact actualExplicitProjectionRegionalSquareJan02 hs F F (fun _=>1) (fun _=>1)
      cutF η K a rF rF' rF rF' 1
  · apply add (refl _)
    apply stationaryC
    · intro i j p;rfl
    · exact actualExplicitProjectionRegionalSquareJan02 hs F F (fun _=>1) (fun _=>1)
        cutF η K a rF rF' rF rF' 1
  · exact actualExplicitProjectionRegionalSquareJan02 (hs++[s]) U U (fun _=>1) (fun _=>1)
      cutC η K a rC rC' rC rC' s.L
  · intro i j p;rfl

/-- Actual grouped residual numeric replay, comparing the
paired full flat block with its genuine raw shape and one
same canonical lifted adjoint transport. -/
theorem actualCompressionResidualReadMetadataJan02(z ζ:ℂ):
    (ResIso z ζ).SameNumerical:=by
  intro i j p
  let P:=actualCorrectedSymPairedCompressionExplicitIsoJan02 hs s X F U cutF cutC η K a rX rF rC Gin z ζ
  let P':=actualCorrectedSymPairedCompressionExplicitIsoJan02 hs s X F U cutF cutC η K a rX' rF' rC' Gin' z ζ
  let q:=(ProdIso z ζ).shape i j p
  change P.flat.coeff i j (P.shape i j p) *
    Paper.adjoint (actualOccupiedPaperTransport X (actualSpinCompressionFineSite s.L i)
      (canonicalRoute (P.raw.lift i j p)))-P.raw.coeff i j p=
    P'.flat.coeff i j (P'.shape i j q) *
    Paper.adjoint (actualOccupiedPaperTransport X (actualSpinCompressionFineSite s.L i)
      (canonicalRoute (P'.raw.lift i j q)))-P'.raw.coeff i j q
  have hraw:=actualCompressionProductReadMetadataJan02 hs s X F U cutF cutC η K a rX rX' rF rF' rC rC'
    Gin Gin' uG hG z ζ i j p
  have hflat:=actualCompressionProductReadMetadataJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rX' rF rF' rC rC' (Gin.scale 0) (Gin'.scale 0)
    (uG.scale 0 0) (numerical_scale uG hG 0) 0 ζ i j (P.shape i j p)
  have square:=actualCompressionMetadataFlatSquareJan02 hs s X F U cutF cutC η K a rX rX' rF rF' rC rC'
    Gin Gin' uG z ζ i j p
  rw [square] at hflat
  rw [hraw,(ProdIso z ζ).lift i j p,hflat]

theorem actualCompressionResolventReadMetadataJan02(z ζ:ℂ):
    (InvIso z ζ).SameNumerical:=by
  unfold actualCorrectedSymCompressionResolventBetweenIsoJan02 compressionInverse
  apply numerical_mul
  · intro i j p;rfl
  · exact numerical_series _ (numerical_pow _ (actualCompressionResidualReadMetadataJan02
      hs s X F U cutF cutC η K a rX rX' rF rF' rC rC' Gin Gin' uG hG z ζ)) _

theorem actualKTReadMetadataJan02(z:ℂ):
    (KTIso z).SameNumerical:=by
  unfold actualCorrectedSymKTBetweenIsoJan02
  apply numerical_KT
  · intro i j p;rfl
  · exact actualHistoryProjectionReadMetadataJan02 hs F cutF η K a rF rF' 1
  · exact numerical_add _ _ (numerical_refl _) (numerical_stationaryC uG _ hG
      (actualHistoryProjectionReadMetadataJan02 hs F cutF η K a rF rF' 1))
  · exact actualHistoryProjectionReadMetadataJan02 (hs++[s]) U cutC η K a rC rC' s.L
  · exact actualCompressionResolventReadMetadataJan02 hs s X F U cutF cutC η K a rX rX' rF rF' rC rC'
      Gin Gin' uG hG z 0
local notation "ParticleIso" z=>actualCorrectedSymParticleBetweenIsoJan02 hs s X X F F U U
  cutF cutC η K a rX rX' rF rF' rC rC' Gin Gin' uG z z
local notation "HoleIso" z=>actualCorrectedSymHoleBetweenIsoJan02 hs s X X F F U U
  cutF cutC η K a rX rX' rF rF' rC rC' Gin Gin' uG z z

theorem actualRawParticleReadMetadataJan02(z:ℂ):
    (ParticleIso z).SameNumerical:=by
  unfold actualCorrectedSymParticleBetweenIsoJan02 particle
  apply numerical_mul
  · exact numerical_right _ (actualKTReadMetadataJan02 hs s X F U cutF cutC η K a
      rX rX' rF rF' rC rC' Gin Gin' uG hG z)
  · apply numerical_AF
    intro i j p;rfl

theorem actualRawHoleReadMetadataJan02(z:ℂ):
    (HoleIso z).SameNumerical:=by
  unfold actualCorrectedSymHoleBetweenIsoJan02 hole
  apply numerical_mul
  · apply numerical_mul
    · apply numerical_mul
      · exact numerical_add _ _ (numerical_refl _) (numerical_stationaryC uG _ hG
          (actualHistoryProjectionReadMetadataJan02 hs F cutF η K a rF rF' 1))
      · exact numerical_left _ (actualKTReadMetadataJan02 hs s X F U cutF cutC η K a
          rX rX' rF rF' rC rC' Gin Gin' uG hG z)
    · apply numerical_AG
      intro i j p;rfl
  · exact actualHistoryProjectionReadMetadataJan02 (hs++[s]) U cutC η K a rC rC' s.L

/-- Core exact sharp subtraction reindexing. This receives the
actual original raw/flat square (numbered path labels), the
actual metadata coefficient replay on both banks, and keeps
the genuine lift and same X transporter. Every path retained. -/
theorem actualGroupedEndMetadataReplayJan02 {I J:Type}
    {raw raw' flat flat':ActualCountableColorPath I J Read}
    (u:ActualOldColorPathLiftIso432 raw raw')
    (v:ActualOldColorPathLiftIso432 raw flat)
    (v':ActualOldColorPathLiftIso432 raw' flat')
    (w:ActualOldColorPathLiftIso432 flat flat')
    (hu:u.SameNumerical)(hw:w.SameNumerical)
    (hsq:ActualOldPathShapeSquare432 u v v' w)
    (site:I→Paper.Lattice N):
    (⟨u.shape,u.lift⟩:ActualOldColorPathLiftIso432
      (actualGroupedEndDifference raw flat v.shape site X rX a)
      (actualGroupedEndDifference raw' flat' v'.shape site X rX' a)).SameNumerical:=by
  intro i j p
  change raw.coeff i j p-flat.coeff i j (v.shape i j p)*
    Paper.adjoint (actualOccupiedPaperTransport X (site i) (canonicalRoute (raw.lift i j p)))=
    raw'.coeff i j (u.shape i j p)-flat'.coeff i j (v'.shape i j (u.shape i j p))*
    Paper.adjoint (actualOccupiedPaperTransport X (site i) (canonicalRoute (raw'.lift i j (u.shape i j p))))
  have hflat:=hw i j (v.shape i j p)
  rw [hsq i j p] at hflat
  rw [hu i j p,hflat,u.lift i j p]

local notation "F0" => (fun _=>1)
local notation "G0" => Gin.scale 0
local notation "G0'" => Gin'.scale 0
local notation "e0" => (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
  ActualOldColorPathLiftIso432 Gin G0)
local notation "e1" => (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
  ActualOldColorPathLiftIso432 Gin' G0')
local notation "InvToFlat" z ζ=>actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X F0 F F0 U F0
  cutF cutC η K a rX rX rF rF rC rC Gin G0 e0 z 0 ζ ζ
local notation "InvToFlat'" z ζ=>actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X F0 F F0 U F0
  cutF cutC η K a rX' rX' rF' rF' rC' rC' Gin' G0' e1 z 0 ζ ζ
local notation "InvFlat" ζ=>actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s F0 F0 F0 F0 F0 F0
  cutF cutC η K a rX rX' rF rF' rC rC' G0 G0' (uG.scale 0 0) 0 0 ζ ζ
local notation "KTToFlat" z=>actualCorrectedSymKTBetweenIsoJan02 hs s X F0 F F0 U F0
  cutF cutC η K a rX rX rF rF rC rC Gin G0 e0 z 0
local notation "KTToFlat'" z=>actualCorrectedSymKTBetweenIsoJan02 hs s X F0 F F0 U F0
  cutF cutC η K a rX' rX' rF' rF' rC' rC' Gin' G0' e1 z 0
local notation "KTFlat"=>actualCorrectedSymKTBetweenIsoJan02 hs s F0 F0 F0 F0 F0 F0
  cutF cutC η K a rX rX' rF rF' rC rC' G0 G0' (uG.scale 0 0) 0 0

theorem actualCompressionResolventMetadataSquareJan02(z ζ:ℂ):
    ActualOldPathShapeSquare432 (InvIso z ζ) (InvToFlat z ζ) (InvToFlat' z ζ) (InvFlat ζ):=by
  unfold actualCorrectedSymCompressionResolventBetweenIsoJan02 compressionInverse
  apply mul
  · intro i j p;rfl
  · exact series (fun n=>pow (actualCompressionMetadataFlatSquareJan02 hs s X F U
      cutF cutC η K a rX rX' rF rF' rC rC' Gin Gin' uG z ζ) n)
      (fun _=>1) (fun _=>1) (fun _=>1) (fun _=>1)

theorem actualKTMetadataSquareJan02(z:ℂ):
    ActualOldPathShapeSquare432 (KTIso z) (KTToFlat z) (KTToFlat' z) KTFlat:=by
  unfold actualCorrectedSymKTBetweenIsoJan02
  apply KT
  · intro i j p;rfl
  · exact actualExplicitProjectionRegionalSquareJan02 hs F F F0 F0 cutF η K a rF rF' rF rF' 1
  · apply add (refl _)
    apply stationaryC
    · intro i j p;rfl
    · exact actualExplicitProjectionRegionalSquareJan02 hs F F F0 F0 cutF η K a rF rF' rF rF' 1
  · exact actualExplicitProjectionRegionalSquareJan02 (hs++[s]) U U F0 F0 cutC η K a rC rC' rC rC' s.L
  · exact actualCompressionResolventMetadataSquareJan02 hs s X F U cutF cutC η K a
      rX rX' rF rF' rC rC' Gin Gin' uG z 0

theorem actualParticleMetadataSquareJan02(z:ℂ):
    ActualOldPathShapeSquare432 (ParticleIso z)
      (actualCorrectedSymParticleBetweenIsoJan02 hs s X F0 F F0 U F0
        cutF cutC η K a rX rX rF rF rC rC Gin G0 e0 z 0)
      (actualCorrectedSymParticleBetweenIsoJan02 hs s X F0 F F0 U F0
        cutF cutC η K a rX' rX' rF' rF' rC' rC' Gin' G0' e1 z 0)
      (actualCorrectedSymParticleBetweenIsoJan02 hs s F0 F0 F0 F0 F0 F0
        cutF cutC η K a rX rX' rF rF' rC rC' G0 G0' (uG.scale 0 0) 0 0):=by
  unfold actualCorrectedSymParticleBetweenIsoJan02 particle
  apply mul
  · exact right (actualKTMetadataSquareJan02 hs s X F U cutF cutC η K a rX rX' rF rF'
      rC rC' Gin Gin' uG z)
  · apply AF
    intro i j p;rfl

theorem actualHoleMetadataSquareJan02(z:ℂ):
    ActualOldPathShapeSquare432 (HoleIso z)
      (actualCorrectedSymHoleBetweenIsoJan02 hs s X F0 F F0 U F0
        cutF cutC η K a rX rX rF rF rC rC Gin G0 e0 z 0)
      (actualCorrectedSymHoleBetweenIsoJan02 hs s X F0 F F0 U F0
        cutF cutC η K a rX' rX' rF' rF' rC' rC' Gin' G0' e1 z 0)
      (actualCorrectedSymHoleBetweenIsoJan02 hs s F0 F0 F0 F0 F0 F0
        cutF cutC η K a rX rX' rF rF' rC rC' G0 G0' (uG.scale 0 0) 0 0):=by
  unfold actualCorrectedSymHoleBetweenIsoJan02 hole
  apply mul
  · apply mul
    · apply mul
      · apply add (refl _)
        apply stationaryC
        · intro i j p;rfl
        · exact actualExplicitProjectionRegionalSquareJan02 hs F F F0 F0 cutF η K a rF rF' rF rF' 1
      · exact left (actualKTMetadataSquareJan02 hs s X F U cutF cutC η K a
          rX rX' rF rF' rC rC' Gin Gin' uG z)
    · apply AG; intro i j p;rfl
  · exact actualExplicitProjectionRegionalSquareJan02 (hs++[s]) U U F0 F0 cutC η K a rC rC' rC rC' s.L

/-- Actual grouped sharp particle endpoint: free bank with the
same Fourier/read-map-independent coefficient plus the true
paired raw−transported-flat block. No scalar wave change. -/
theorem actualSharpParticleReadMetadataJan02(Vs:Paper.GaugeField N)
    (rVs rVs':(Paper.Lattice N×Fin 4)→List Read)(z:ℂ):
    ((ActualOldColorPathLiftIso432.add
      ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
      ⟨(ParticleIso z).shape,(ParticleIso z).lift⟩):
      ActualOldColorPathLiftIso432
      (actualCorrectedSymSharpWickExplicitJan02 hs s X F U cutF cutC η K a rX rF rC Gin Vs rVs z).Ep
      (actualCorrectedSymSharpWickExplicitJan02 hs s X F U cutF cutC η K a rX' rF' rC' Gin' Vs rVs' z).Ep).SameNumerical:=by
  apply numerical_add
  · intro i j p;rfl
  · exact actualGroupedEndMetadataReplayJan02 X a rX rX' _ _ _ _
      (actualRawParticleReadMetadataJan02 hs s X F U cutF cutC η K a
        rX rX' rF rF' rC rC' Gin Gin' uG hG z)
      (actualRawParticleReadMetadataJan02 hs s F0 F0 F0 cutF cutC η K a
        rX rX' rF rF' rC rC' G0 G0' (uG.scale 0 0) (numerical_scale uG hG 0) 0)
      (actualParticleMetadataSquareJan02 hs s X F U cutF cutC η K a
        rX rX' rF rF' rC rC' Gin Gin' uG z) _

theorem actualSharpHoleReadMetadataJan02(Vs:Paper.GaugeField N)
    (rVs rVs':(Paper.Lattice N×Fin 4)→List Read)(z:ℂ):
    ((ActualOldColorPathLiftIso432.add
      ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
      ⟨(HoleIso z).shape,(HoleIso z).lift⟩):
      ActualOldColorPathLiftIso432
      (actualCorrectedSymSharpWickExplicitJan02 hs s X F U cutF cutC η K a rX rF rC Gin Vs rVs z).Eh
      (actualCorrectedSymSharpWickExplicitJan02 hs s X F U cutF cutC η K a rX' rF' rC' Gin' Vs rVs' z).Eh).SameNumerical:=by
  apply numerical_add
  · intro i j p;rfl
  · exact actualGroupedEndMetadataReplayJan02 X a rX rX' _ _ _ _
      (actualRawHoleReadMetadataJan02 hs s X F U cutF cutC η K a
        rX rX' rF rF' rC rC' Gin Gin' uG hG z)
      (actualRawHoleReadMetadataJan02 hs s F0 F0 F0 cutF cutC η K a
        rX rX' rF rF' rC rC' G0 G0' (uG.scale 0 0) (numerical_scale uG hG 0) 0)
      (actualHoleMetadataSquareJan02 hs s X F U cutF cutC η K a
        rX rX' rF rF' rC rC' Gin Gin' uG z) _

/-- Original internal compression M0 numerical source. The
complement Mc is the original read-free identity minus this
same internal bank. P/Pc instead use the actual repaired
Vstar projection; do not substitute compatible F there. -/
theorem actualInternalReadMetadataJan02(z:ℂ):
    (ActualOldColorPathLiftIso432.internal
      (⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:
        ActualOldColorPathLiftIso432 (actualOldHistoryCurrentS432 s X cutF a rX)
          (actualOldHistoryCurrentS432 s X cutF a rX'))
      ((ActualOldColorPathLiftIso432.refl _).add
        (uG.stationaryC (actualOldHistorySymmetricProjectionIso432 hs F F cutF η K a rF rF' 1)))
      (KTIso z) z z).SameNumerical:=by
  unfold internal
  apply numerical_mul
  · apply numerical_mul
    · exact numerical_add _ _ (numerical_refl _) (numerical_stationaryC uG _ hG
        (actualHistoryProjectionReadMetadataJan02 hs F cutF η K a rF rF' 1))
    · exact numerical_left _ (actualKTReadMetadataJan02 hs s X F U cutF cutC η K a
        rX rX' rF rF' rC rC' Gin Gin' uG hG z)
  · apply numerical_AF; intro i j p;rfl

end
end Step17Source.Occupied.Marked
