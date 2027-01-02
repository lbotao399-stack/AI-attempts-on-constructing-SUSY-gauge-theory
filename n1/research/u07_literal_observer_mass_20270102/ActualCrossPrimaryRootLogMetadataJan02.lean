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

section Physical
variable {NN MM:ℕ+}{RR:Type}{agree:RR→Prop}
variable (hhs:List ActualSmoothOccupiedStep)(ss:ActualSmoothOccupiedStep)
variable (XX XX' FF FF':Paper.GaugeField NN)(UU UU':Paper.GaugeField MM)
variable (cF:Paper.Lattice NN)(cC:Paper.Lattice MM)(eta kappa a0:ℝ)
variable (rx rx' RX rf rf' RF:(Paper.Lattice NN×Fin 4)→List RR)
variable (rc rc' RC:(Paper.Lattice MM×Fin 4)→List RR)
variable (G1 G2 G3 G4:ActualCountableColorPath (SpinSite NN) (SpinSite NN) RR)
variable (g12:ActualOldColorPathLiftIso432 G1 G2)(g13:ActualOldColorPathLiftIso432 G1 G3)
variable (g34:ActualOldColorPathLiftIso432 G3 G4)
variable (h12:g12.SameNumerical)(h34:g34.SameNumerical)
variable (h24:ActualCountablePathReadAgreement432 G2 G4 agree)
variable (hG4:ActualOldPathShapeSquare432 g12 g13 h24.liftIso g34)
variable (hX:∀e,(∀b∈RX e,agree b)→XX e=XX' e)
variable (hF:∀e,(∀b∈RF e,agree b)→FF e=FF' e)
variable (hU:∀e,(∀b∈RC e,agree b)→UU e=UU' e)
local notation "A1" z=>actualCorrectedSymContourExplicitJan02 hhs ss XX FF UU
  cF cC eta kappa a0 rx rf rc G1 z
local notation "F1" z=>actualCorrectedSymContourExplicitJan02 hhs ss (fun _=>1) (fun _=>1) (fun _=>1)
  cF cC eta kappa a0 rx rf rc (G1.scale 0) z
local notation "pair1" z=>actualCorrectedSymCompressionResolventBetweenIsoJan02 hhs ss XX (fun _=>1)
  FF (fun _=>1) UU (fun _=>1) cF cC eta kappa a0 rx rx rf rf rc rc
  G1 (G1.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z z 0 0
local notation "A2" z=>actualCorrectedSymContourExplicitJan02 hhs ss XX FF UU
  cF cC eta kappa a0 RX RF RC G2 z
local notation "F2" z=>actualCorrectedSymContourExplicitJan02 hhs ss (fun _=>1) (fun _=>1) (fun _=>1)
  cF cC eta kappa a0 RX RF RC (G2.scale 0) z
local notation "pair2" z=>actualCorrectedSymCompressionResolventBetweenIsoJan02 hhs ss XX (fun _=>1)
  FF (fun _=>1) UU (fun _=>1) cF cC eta kappa a0 RX RX RF RF RC RC
  G2 (G2.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z z 0 0
local notation "A3" z=>actualCorrectedSymContourExplicitJan02 hhs ss XX' FF' UU'
  cF cC eta kappa a0 rx' rf' rc' G3 z
local notation "F3" z=>actualCorrectedSymContourExplicitJan02 hhs ss (fun _=>1) (fun _=>1) (fun _=>1)
  cF cC eta kappa a0 rx' rf' rc' (G3.scale 0) z
local notation "pair3" z=>actualCorrectedSymCompressionResolventBetweenIsoJan02 hhs ss XX' (fun _=>1)
  FF' (fun _=>1) UU' (fun _=>1) cF cC eta kappa a0 rx' rx' rf' rf' rc' rc'
  G3 (G3.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z z 0 0
local notation "A4" z=>actualCorrectedSymContourExplicitJan02 hhs ss XX' FF' UU'
  cF cC eta kappa a0 RX RF RC G4 z
local notation "F4" z=>actualCorrectedSymContourExplicitJan02 hhs ss (fun _=>1) (fun _=>1) (fun _=>1)
  cF cC eta kappa a0 RX RF RC (G4.scale 0) z
local notation "pair4" z=>actualCorrectedSymCompressionResolventBetweenIsoJan02 hhs ss XX' (fun _=>1)
  FF' (fun _=>1) UU' (fun _=>1) cF cC eta kappa a0 RX RX RF RF RC RC
  G4 (G4.scale 0) ⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩ z z 0 0

local notation "I12" z=>actualCorrectedSymCompressionResolventBetweenIsoJan02 hhs ss XX XX FF FF UU UU
  cF cC eta kappa a0 rx RX rf RF rc RC G1 G2 g12 z z 0 0
local notation "I13" z=>actualCorrectedSymCompressionResolventBetweenIsoJan02 hhs ss XX XX' FF FF' UU UU'
  cF cC eta kappa a0 rx rx' rf rf' rc rc' G1 G3 g13 z z 0 0
local notation "I34" z=>actualCorrectedSymCompressionResolventBetweenIsoJan02 hhs ss XX' XX' FF' FF' UU' UU'
  cF cC eta kappa a0 rx' RX rf' RF rc' RC G3 G4 g34 z z 0 0
local notation "R24" z=>actualCorrectedSymActualContourReadJan02 hhs ss XX XX' FF FF' UU UU'
  cF cC eta kappa a0 RX RF RC G2 G4 hX hF hU h24 z

/-- Exact actual scalar Log before root/contour summation,
across distinct original physical fields and metadata maps.
Genuine common-map physical reads at spectral zero imply
all required selected contour reads by original donor. -/
theorem actualCrossPrimaryRootLogNumericJan02(z:ℂ)(lo hi:ℝ)(i:SpinCompression NN MM)
    (p:((A1 z).bank 0).Path i i)
    (hp:∀b∈((A2 z).bank 0).reads i i ((I12 z).shape i i p),agree b):
    actualRootLogPathDifference (A1 z) (F1 z) (fun j=>(pair1 z).shape j j) lo hi i p=
      actualRootLogPathDifference (A3 z) (F3 z) (fun j=>(pair3 z).shape j j) lo hi i
        ((I13 z).shape i i p):=by
  have hAB:=actualRootLogDifferenceMetadataJan02 hhs ss XX FF UU cF cC eta kappa a0
    rx RX rf RF rc RC G1 G2 g12 h12 z lo hi i p
  have hCD:=actualRootLogDifferenceMetadataJan02 hhs ss XX' FF' UU' cF cC eta kappa a0
    rx' RX rf' RF rc' RC G3 G4 g34 h34 z lo hi i ((I13 z).shape i i p)
  have hBD:=actualCorrectedSymTrialRootLogDifferenceReadEqJan02 hhs ss XX XX' FF FF' UU UU'
    cF cC eta kappa a0 RX RF RC G2 G4 hX hF hU h24 z lo hi i ((I12 z).shape i i p) hp
  have hShape:=actualCorrectedSymResolventReadLiftIsoJan02 hhs ss XX XX' FF FF' UU UU'
    cF cC eta kappa a0 RX RF RC hX hF hU G2 G4 h24 z 0
  have hSquare:=actualCrossPrimarySpectralResolventSquareJan02 hhs ss XX XX XX' XX' FF FF FF' FF'
    UU UU UU' UU' cF cC eta kappa a0 rx RX rx' RX rf RF rf' RF rc RC rc' RC
    G1 G2 G3 G4 g12 g13 h24.liftIso g34 hG4 z 0 0 0 0 i i p
  rw [←hShape] at hSquare
  rw [←hSquare] at hBD
  exact hAB.trans (hBD.trans hCD.symm)
end Physical

end
end Step17Source.Occupied.Marked
