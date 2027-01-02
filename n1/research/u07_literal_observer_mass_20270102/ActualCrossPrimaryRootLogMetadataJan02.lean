import ActualCrossPrimaryCompressionShapeSquareJan02
import ActualCorrectedSymTrialFlatContourReadJan02

/-! Actual rooted contour remapping with different physical
read maps: retain one numbered root at ζ=0 and its true
spectral sameShape. Same-wave scalar flat comparator uses
z (not the zero-wave sharp particle/hole comparator). -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open ActualOldColorPathLiftIso432 ActualOldPathShapeSquare432
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read:Type}
variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (X F:Paper.GaugeField N)(U:Paper.GaugeField M)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rX' rF rF':(Paper.Lattice N×Fin 4)→List Read)
variable (rC rC':(Paper.Lattice M×Fin 4)→List Read)
variable (Gin Gin':ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (uG:ActualOldColorPathLiftIso432 Gin Gin')(hG:uG.SameNumerical)
local notation "A" z=>actualCorrectedSymContourExplicitJan02 hs s X F U cutF cutC η K a rX rF rC Gin z
local notation "B" z=>actualCorrectedSymContourExplicitJan02 hs s X F U cutF cutC η K a rX' rF' rC' Gin' z
local notation "I" z ζ=>actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X X F F U U
  cutF cutC η K a rX rX' rF rF' rC rC' Gin Gin' uG z z ζ ζ

theorem actualRootLogReadMetadataJan02(z:ℂ)(lo hi:ℝ)
    (i:SpinCompression N M)(p:((A z).bank 0).Path i i):
    actualRootLogPathCoeff (A z) lo hi i p=
      actualRootLogPathCoeff (B z) lo hi i ((I z 0).shape i i p):=by
  unfold actualRootLogPathCoeff
  congr 1
  apply congrArg (fun f:ℝ→ℂ=>∫t in (0:ℝ)..1,f t)
  funext t
  let ζ:=actualCompressionContourPoint lo hi t
  have hGsq:ActualOldPathShapeSquare432 uG (refl Gin) (refl Gin') uG:=by
    intro i j p;rfl
  have hsquare:=actualCrossPrimarySpectralResolventSquareJan02 hs s X X X X F F F F U U U U
    cutF cutC η K a rX rX' rX rX' rF rF' rF rF' rC rC' rC rC'
    Gin Gin' Gin Gin' uG (refl Gin) (refl Gin') uG hGsq z 0 0 ζ ζ i i p
  have h:=actualCompressionResolventReadMetadataJan02 hs s X F U cutF cutC η K a
    rX rX' rF rF' rC rC' Gin Gin' uG hG z ζ i i ((A z).sameShape ζ i i p)
  change ((A z).bank ζ).coeff i i ((A z).sameShape ζ i i p)=
    ((B z).bank ζ).coeff i i ((I z ζ).shape i i ((A z).sameShape ζ i i p)) at h
  rw [hsquare] at h
  dsimp only
  rw [h]

/-- Metadata replay for actual same-wave raw-minus-flat
root log. The true flat path pairing is the zero-spectral
compression isomorphism with unchanged z and Gin labels
scaled zero. It is not an independently chosen subtraction. -/
theorem actualRootLogDifferenceMetadataJan02(z:ℂ)(lo hi:ℝ)
    (i:SpinCompression N M)(p:((A z).bank 0).Path i i):
    let F0:=actualCorrectedSymContourExplicitJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1)
      cutF cutC η K a rX rF rC (Gin.scale 0) z
    let F1:=actualCorrectedSymContourExplicitJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1)
      cutF cutC η K a rX' rF' rC' (Gin'.scale 0) z
    let u:=actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X (fun _=>1) F (fun _=>1) U (fun _=>1)
      cutF cutC η K a rX rX rF rF rC rC Gin (Gin.scale 0)
      ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z z 0 0
    let v:=actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X (fun _=>1) F (fun _=>1) U (fun _=>1)
      cutF cutC η K a rX' rX' rF' rF' rC' rC' Gin' (Gin'.scale 0)
      ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z z 0 0
    actualRootLogPathDifference (A z) F0 (fun j=>u.shape j j) lo hi i p=
      actualRootLogPathDifference (B z) F1 (fun j=>v.shape j j) lo hi i ((I z 0).shape i i p):=by
  dsimp only
  unfold actualRootLogPathDifference
  rw [actualRootLogReadMetadataJan02 hs s X F U cutF cutC η K a rX rX' rF rF' rC rC' Gin Gin' uG hG z lo hi i p]
  let e0:ActualOldColorPathLiftIso432 Gin (Gin.scale 0):=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  let e1:ActualOldColorPathLiftIso432 Gin' (Gin'.scale 0):=⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩
  have hE:ActualOldPathShapeSquare432 uG e0 e1 (uG.scale 0 0):=by intro i j p;rfl
  have hS:=actualCrossPrimarySpectralResolventSquareJan02 hs s X X (fun _=>1) (fun _=>1)
    F F (fun _=>1) (fun _=>1) U U (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rX' rX rX' rF rF' rF rF' rC rC' rC rC'
    Gin Gin' (Gin.scale 0) (Gin'.scale 0) uG e0 e1 (uG.scale 0 0) hE z 0 0 0 0 i i p
  have hf:=actualRootLogReadMetadataJan02 hs s (fun _=>1) (fun _=>1) (fun _=>1)
    cutF cutC η K a rX rX' rF rF' rC rC' (Gin.scale 0) (Gin'.scale 0)
    (uG.scale 0 0) (numerical_scale uG hG 0) z lo hi i
    ((actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s X (fun _=>1) F (fun _=>1)
      U (fun _=>1) cutF cutC η K a rX rX rF rF rC rC Gin (Gin.scale 0)
      e0 z z 0 0).shape i i p)
  rw [hS] at hf
  rw [hf]

end
end Step17Source.Occupied.Marked
