import ActualFirstPostBoxProbes432
import ActualFirstAugmentedGlobalOwnerHull432

/-! Exact original mandatory full-owner hull before the *two*
geometry augmentations, then actual post path owner hits on the
same selected decorated support. No numerical predicate decides
a graph component. Source candidate; no strict native replay. -/
noncomputable section
namespace Step17Source.Occupied.Marked.OlderReferenceFirst
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualGeneratedSeedGeometry851 XuGap.NativeSchwartz
open XuGap.ActualOrdinaryProjectedComponentWindow851
open scoped BigOperators
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}[Fintype Seed]
variable (sites:Seed→Finset(NativeSite M.val))(r:ℝ)
local notation "Owner"=>originalFullSeedComponent851 sites r
local instance : DecidableEq Owner:=Classical.decEq _
variable {E K Optional:Type*}[Fintype E][DecidableEq E][DecidableEq K][DecidableEq Optional]
variable (mult:E→ℕ)(Kset:Finset K)(O:Finset Optional)(m nr:ℕ)
local notation "Bset"=>actualOldGlobalFullOwnerRoster432 sites r
local notation "Bank"=>actualOccupiedSelectedBank mult Bset Kset O
local notation "MarkBank"=>actualWickAugmentedBank Bank m
local notation "Aug"=>actualWickAugmentedBank MarkBank nr
local notation "Key"=>ActualSelectedGasKey Aug

/-- Original whole B hull is put in original base read. Both
subsequent actual marked-origin and route augmentations retain
it, so the SAME original own-window/Gaussian factor theorem
applies on the final graph, not a post-hoc component merge. -/
def firstOriginalFullOwnerBaseRead432
    (old:ActualSelectedGasKey Bank→ActualOutputDecoratedRead N M)
    (k:ActualSelectedGasKey Bank):ActualOutputDecoratedRead N M:=
  let d:=old k
  match k.val with
  | .inl o=>{d with output:=d.output∪actualOldGlobalFullOwnerHull432 sites r o}
  | .inr _=>d

def firstDoubleAugmentedOwnerKey432(o:{o:Owner//o∈Bset}):Key:=
  actualWickAugmentedOldKey MarkBank nr
    (actualWickAugmentedOldKey Bank m
      (actualOldGlobalFullOwnerGasKey432 sites r mult Kset O o))

variable (L:ℕ)(cutN:Paper.Lattice N)
variable (D:Key→ActualOutputDecoratedRead N M)
local notation "support"=>projectedDecoratedSupport N M L cutN
local notation "key"=>firstDoubleAugmentedOwnerKey432 sites r mult Kset O m nr
/-- Literal existing B owners whose FULL actual required hull
intersects this already enlarged source footprint. Distinct hit
owners are retained; choice of one for positive bound only. -/
def firstActualPostOwnerHits432(k:Key):Finset Owner:=
  Bset.filter fun o=>¬Disjoint (support (D k)) (actualOldGlobalFullOwnerHull432 sites r o)

def firstActualPostShortNoOwner432(short:Bool)(k:Key):Bool:=
  short && (firstActualPostOwnerHits432 sites r mult Kset O m nr L cutN D k).isEmpty

theorem firstActualPostOwnerHitJoin432
    (hHull:∀o:{o:Owner//o∈Bset},actualOldGlobalFullOwnerHull432 sites r o.val⊆support (D (key o)))
    (k:Key)(o:Owner)(ho:o∈firstActualPostOwnerHits432 sites r mult Kset O m nr L cutN D k):
    actualPhysicalComponentOf N M L cutN Aug D k=
      actualPhysicalComponentOf N M L cutN Aug D (key ⟨o,(Finset.mem_filter.mp ho).1⟩):=by
  classical
  have hi:¬Disjoint (support (D k)) (actualOldGlobalFullOwnerHull432 sites r o):=
    (Finset.mem_filter.mp ho).2
  obtain ⟨x,hx,hxo⟩:=Finset.not_disjoint_iff.mp hi
  exact (actualPhysicalComponentOf_exact N M L cutN Aug D _ _).mpr
    (actualProjectedSharedRead_join N M L cutN D _ _ x hx
      (hHull ⟨o,(Finset.mem_filter.mp ho).1⟩ hxo))

/-- In the actual no-owner short case no original seed's full
required projected halo can meet this expanded source. This is
structural; actual intact default-to-weak implication uses the
original physical typed seed coverage on these exact queries. -/
theorem firstActualPostNoOwnerDisjointSeed432(k:Key)
    (hNo:(firstActualPostOwnerHits432 sites r mult Kset O m nr L cutN D k).isEmpty)
    (s:Seed):Disjoint (support (D k)) (originalFullSeedHalo851 sites r s):=by
  classical
  let o:=originalFullSeedOwner851 sites r s
  have ho:o∈Bset:=Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩
  have hs:originalFullSeedHalo851 sites r s⊆actualOldGlobalFullOwnerHull432 sites r o:=by
    intro x hx
    exact (actualOldGlobalFullOwnerHull_mem432 sites r _ x).mpr ⟨s,rfl,hx⟩
  by_contra hn
  have hbad:¬Disjoint (support (D k)) (actualOldGlobalFullOwnerHull432 sites r o):=by
    intro hd
    exact hn (hd.mono_right hs)
  have hm:o∈firstActualPostOwnerHits432 sites r mult Kset O m nr L cutN D k:=
    Finset.mem_filter.mpr ⟨ho,hbad⟩
  simpa [hNo] using hm

end Step17Source.Occupied.Marked.OlderReferenceFirst
