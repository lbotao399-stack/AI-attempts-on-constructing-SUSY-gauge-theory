import ActualFirstIntactPrLikelihood432
import ActualFirstHardTwoOwnerInput432
import Step05ActualFirstHeldMandatoryPhysicalGeometry432

/-! Literal physical projected patch proof for H1-only
reverse likelihood. The complete actual raw predictor
proof-fill faces are inside this before-L fixed projected
radius, so optional defaults outside H1 are intact. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualChosenSeedSector851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualGeneratedComponentIntegrated851
  XuGap.NativeSchwartz
open scoped Classical BigOperators
variable {Y Seed F B C K A H Fr De Tag Pr Z:Type*}
  [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B][Fintype C]
  [Fintype K][Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]
variable (G:ActualOwnerGeometry (Y:=Y)(Seed:=Seed)(F:=F)(B:=B)(C:=C)(K:=K)
  (A:=A)(H:=H)(Fr:=Fr)(De:=De)(Tag:=Tag)(Pr:=Pr))
variable (Sf:Finset F)(incidence:F→Finset Y)(R0:ℝ)

/-- Fixed conservative physical proof patch: every raw fine
face with an actual projected vertex within R0 of one of
the literal registered tag anchors. No numeric filter. -/
def actualFirstLikelihoodProofPatch432(k:Tag):Finset F:=
  Finset.univ.filter fun p=>∃x∈G.anchorsTag k,∃y∈incidence p,dist x y≤R0

theorem actualFirstLikelihoodPatchOutside432
    (hR:R0≤G.r)
    (hSeed:∀p∈Sf,∀y∈incidence p,∃s:Seed,y∈G.sites s)
    (k:Tag)(hout:¬actualFirstLikelihoodRequired432 G k):
    Disjoint Sf (actualFirstLikelihoodProofPatch432 G incidence R0 k):=by
  apply Finset.disjoint_left.mpr
  intro p hp hpatch
  obtain ⟨x,hx,y,hy,hd⟩:=(Finset.mem_filter.mp hpatch).2
  obtain ⟨s,hs⟩:=hSeed p hp y hy
  apply hout
  refine ⟨s,x,hx,y,hs,?_⟩
  simpa [OriginalShortMandatoryKind851.radius] using hd.trans hR

end Step17Source.Occupied.Marked

noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualChosenSeedSector851 XuGap.ActualPhysicalRowPriceBinding851
variable (N M:ℕ+)(L:ℕ)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {F B C K H:Type*}[Fintype F][Fintype B][Fintype C][Fintype K]
  [DecidableEq F][DecidableEq B][DecidableEq C]
variable (X:H→Input (n:=(N*2).val)(m:=M.val)(F:=F)(B:=B)(C:=C)(K:=K))
variable (h0:H)(Sf:Finset F)(Sn:Finset B)(Bad:Finset (NativeSite M.val))

/-- Exact true raw fine projection and actual selected seed
site support. The source is the original firstGeneratedSeedSites
on the same identity-channel copied input, not raw numerical
selection. -/
def actualFirstLikelihoodFineIncidence432(p:F):Finset (NativeSite M.val):=
  firstFineIncident N M L cutN (componentFineFace N M cutF X h0 p)

theorem actualFirstLikelihoodActualSeedIncidence432
    (p:F)(hp:p∈Sf)(y:NativeSite M.val)
    (hy:y∈actualFirstLikelihoodFineIncidence432 N M L cutF cutN X h0 p):
    ∃s:actualChosenSeeds Sf Sn Bad,
      y∈firstGeneratedSeedSites N M L cutF cutN X h0 id Sf Sn Bad s:=by
  classical
  let s:actualChosenSeeds Sf Sn Bad:=⟨Sum.inl p,by simp [actualChosenSeeds,hp]⟩
  exact ⟨s,hy⟩

end Step17Source.Occupied.Marked
