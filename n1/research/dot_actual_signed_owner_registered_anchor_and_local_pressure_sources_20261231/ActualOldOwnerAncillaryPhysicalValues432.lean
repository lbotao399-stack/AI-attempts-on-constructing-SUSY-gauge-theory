import ActualOldOwnerProfileFactors432
import ActualOwnerComplexHaarDeficit432
import ActualOwnerWindowDiagonalBand432
import ActualOldOwnerAncillaryAbsorb432
import ActualOldReversePhysicalOwnerGeometryValues432

/-! Bind the actual old ordinary ancillary values to U13's same
literal reverse physical owner geometry/values. The determinant
label is one physical link block; actual normalized profile is a
single original physical label; the β normalization is per frozen
fine link. No independent De/Pr or chart law. Source-only. -/
noncomputable section
namespace XuGap
open ActualOldReversePhysicalOwnerGeometryValues432
  ActualGeneratedSeedGeometry851 ActualGeneratedOwnerModulus851
  ActualGeneratedComponentIntegrated851 ActualGeneratedAncillaryQueryCounts851
  ActualOwnerNativeAnchorAffineBind851 ActualSixPhysicalRows851
  ActualPhysicalRowPriceBinding851 ActualFiniteSU2OverlapU01
  NativeSchwartz Step17Source.Occupied.Marked
  ActualPhysicalWindowResidual851
open scoped BigOperators Matrix
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {Seed F B C K H:Type}[Fintype Seed][Fintype F][Fintype B][Fintype C][Fintype K]
  [Fintype H][DecidableEq F][DecidableEq B][DecidableEq C]
variable {Z S:Type*}{TagA TagB Box:Type*}[Fintype TagA][Nonempty TagA]
  [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box]

/-- Actual same geometry with physical paired-log block and all
original profiles. h0 denotes literal identity physical channel. -/
def actualOldOwnerAncillaryGeometry432
    (Xref:H→Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))(h0:H)
    (sites:Seed→Finset (NativeSite m))(r:ℝ)(L:ℕ)(tree:Link n→Bool)
    (potF:H→F→Finset (Link n))(potB:H→B→Finset (Link n))
    (compl:H→K→NativeSite m)(w:H→ℝ)(frozen:Finset (Link n))
    (anchorsTag:ActualOldReverseLikelihoodKey432 m→Finset (NativeSite m))
    (covered:Site n→Bool)(active:Link n→Bool):
    ActualOwnerGeometry (Y:=NativeSite m)(Seed:=Seed)(F:=F)(B:=B)(C:=C)(K:=K)
      (A:=InputRow F B)(H:=H)(Fr:=Link n)(De:=Link n)
      (Tag:=ActualOldReverseLikelihoodKey432 m)(Pr:=ActualOldOwnerProfileKey432 F B n):=
  actualOldReversePhysicalOwnerGeometry432 Xref sites r L tree potF potB compl w
    frozen (fun e=>nativeCenteredParent L e.1) (actualOldDetPhysicalAnchors432 L)
    anchorsTag (actualOldOwnerProfileAnchors432 (Xref h0) L covered active)
    actualOldOwnerProfileKind432

def actualOldOwnerAncillaryValues432
    (X:Z→H→Input (n:=n)(m:=m)(F:=F)(B:=B)(C:=C)(K:=K))(h0:H)
    (w:H→ℝ)
    (affF meanF:Z→H→F→Fin 2→Fin 3→ℝ)
    (affB meanB:Z→H→B→Fin 3→ℝ)
    (j0:ℝ)(β:ℂ)
    (A Aflat:Z→Matrix (Link n×Fin 3) (Link n×Fin 3) ℝ)
    (O Oflat:Z→NativeWindowRoster (Link n×Fin 3))
    (χ rho:ℝ→ℝ)(δ W cchart:ℝ)(Sf:Finset F)(Sn:Finset B)
    (covered:Site n→Bool)(bad:Z→Site n→Bool)(active:Link n→Bool)(rlink:Z→Link n→ℝ)
    (JN:ℕ)
    (siteOK:S→Config n→Site m→Prop)(eligible:S→Config n→Site m→TagA→Prop)
    (bondOK:S→Config n→(Site m→TagA)→Link m→Prop)
    (decode:Link m→(Fin JN→Box)→TagB)
    (x:Z→S)(U:Z→Config n)(a:Site m→TagA)(b:Link m→TagB):
    ActualOwnerValues (Z:=Z)(F:=F)(B:=B)(C:=C)(K:=K)(A:=InputRow F B)
      (H:=H)(De:=Link n)(Tag:=ActualOldReverseLikelihoodKey432 m)
      (Pr:=ActualOldOwnerProfileKey432 F B n):=
  actualOldReversePhysicalOwnerValues432 X w affF meanF affB meanB
    (fun _=>actualOwnerComplexChartSg432 j0 β)
    (fun z e=>((-actualFirstPhysicalDeterminantNegativeLog432
      (A z) (Aflat z) (O z) (Oflat z) (.localPair e):ℝ):ℂ))
    (fun z=>actualOldOwnerProfileValue432 (X z h0) χ rho δ W cchart Sf Sn
      covered (bad z) active (rlink z)) JN siteOK eligible bondOK decode x U a b

end XuGap
