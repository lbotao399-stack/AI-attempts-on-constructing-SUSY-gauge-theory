import Step05ActualFirstActiveProtectedPatchNoSeed432
import ActualFirstHardTwoOwnerInput432
import OriginalActualOutputBadMagnitudeCoverage851

/-! Literal first generated chosen seed incidence, actual Bad
site itself is typed output seed with singleton site roster.
This removes arbitrary hBad for actual generated first input.
Actual inspected output flags agreeing with real physical Bad
is still the original selected-sector contract. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualOutputBadMagnitudeCoverage851 XuGap.ActualPhysicalRowPriceBinding851
variable (N M:ℕ+)(L:ℕ)
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {F B C K H:Type}[Fintype F][Fintype B][Fintype C][Fintype K][Fintype H]
  [DecidableEq F][DecidableEq B][DecidableEq C]
variable (cutFine:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
variable (X:H→Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))

/-- Every actual original chosen output Bad vertex appears in
the exact first generated site roster, before graph construction. -/
theorem actualFirstGeneratedBadSite432
    (h0:H)(Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite M.val))
    (x:NativeSite M.val)(hx:x∈Bad):
    ∃s:actualChosenSeeds Sf Sn Bad,
      x∈firstGeneratedSeedSites N M L cutFine cutN X h0 id Sf Sn Bad s:=by
  classical
  let s:actualChosenSeeds Sf Sn Bad:=⟨.inr (.inr x),by simp [actualChosenSeeds,hx]⟩
  refine ⟨s,?_⟩
  simp [s,firstGeneratedSeedSites]

/-- For this actual generated original chosen seed geometry a
true active-link fixed protected patch cannot meet any output
Bad vertex. Native Bad flags are the actual selected sites,
not an arbitrary independent set. -/
theorem actualFirstGeneratedActivePatchNoBad432
    (h0:H)(Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite M.val))
    (r D:ℝ)(hD:D<10*r)(tree:FineLink N→Bool)(e:FineLink N)
    (he:actualCompoundActiveLink N M L
      (firstGeneratedSeedSites N M L cutFine cutN X h0 id Sf Sn Bad)
      cutN r tree e=true)
    (x:NativeSite M.val)
    (hx:dist (compoundNativeParent N M L cutN e.1) x≤D):
    x∉Bad:=
  actualFirstActivePatchNoBad432 N M L
    (firstGeneratedSeedSites N M L cutFine cutN X h0 id Sf Sn Bad)
    cutN r D hD tree e he Bad
    (fun y hy=>actualFirstGeneratedBadSite432 N M L cutFine cutN X h0 Sf Sn Bad y hy)
    x hx

/-- Actual canonical physical coarse plaquette centered in a
complete active patch is weak, from original Bad consistency.
No arbitrary far numerical failure or fine/noise formal flags
are re-tested. -/
theorem actualFirstGeneratedActiveCoarseWeak432
    (h0:H)(Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite M.val))
    (hBad:Bad=actualOutputBadSites (X h0))
    (r D:ℝ)(hD:D<10*r)(tree:FineLink N→Bool)(e:FineLink N)
    (he:actualCompoundActiveLink N M L
      (firstGeneratedSeedSites N M L cutFine cutN X h0 id Sf Sn Bad)
      cutN r tree e=true)
    (q:C)
    (hq:dist (compoundNativeParent N M L cutN e.1) (toNativeSite ((X h0).cx q))≤D):
    chord ((X h0).coarseGroup q)≤(X h0).tc:=by
  by_contra! hs
  have hb:toNativeSite ((X h0).cx q)∈Bad:=by
    rw [hBad]
    exact actualFlaggedFaceBaseInBad (X h0) q hs
  exact actualFirstGeneratedActivePatchNoBad432 N M L cutFine cutN X
    h0 Sf Sn Bad r D hD tree e he _ hq hb

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstGeneratedActivePatchNoBad432
