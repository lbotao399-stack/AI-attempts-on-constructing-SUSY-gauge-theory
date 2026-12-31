import ActualOldOccupiedPhysicalGuardedPrior432
import B7ActualOldGammaFullOwnerRoster432

/-! Literal old §11.6 complete remoteness decision on the actual
whole-site decorated E argument/stencil roster. All true test
sites, including the short common lifted rectangle when required,
are fixed before choosing physical coordinate resolutions.
Use the same global stage seed/forest mask, not an independent
per-component seed law. Its tested 600r neighborhood is queried
before graph construction. Complete original lifted hull/cover
and per-tensor argument/source receipts remain necessary.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
noncomputable section
variable {N M:ℕ+}{Seed I RR E K:Type}
  [Fintype Seed][Fintype I][DecidableEq I][Fintype RR][DecidableEq E][DecidableEq K]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable (A:ActualOrdinaryHeldPhysicalCoordinates N I RR)(mult:E→ℕ)
local notation "Copy"=>Σe:E,Fin(mult e)
local notation "Y"=>NativeSite M.val
variable (L:ℕ)(sites:Seed→Finset Y)(r:ℝ)(tree:Link N.val→Bool)

/-- Exact original complete test stencil plus the common lifted
rectangle when the actual original short-cover decision requires
it. Project the true selected whole-tensor path reads, all
indicator/negative tests and sharp tree/V paths BEFORE this
quantity. Neither component output flag halo nor later
numerical sign cancellation defines this stencil. -/
structure ActualOldWholeSiteRemoteRead432 where
  stencil:Copy→Finset Y
  short:Copy→Bool
  rectangle:Copy→Finset Y
  nonTree:Copy→Finset (Link N.val)

variable (R:ActualOldWholeSiteRemoteRead432 (N:=N)(M:=M) mult)

def actualOldWholeSiteRemoteTestCore432(c:Copy):Finset Y:=
  R.stencil c ∪ (if R.short c then R.rectangle c else ∅) ∪
    ((R.nonTree c).image fun e=>nativeCenteredParent (m:=M.val) L e.1) ∪
    ((R.nonTree c).image fun e=>nativeCenteredParent (m:=M.val) L (advance e.1 e.2))

def actualOldWholeSiteRemote600Read432(c:Copy):Finset Y:=by
  classical
  exact Finset.univ.filter (fun x=>∃y∈actualOldWholeSiteRemoteTestCore432 L R c,dist x y≤600*r)

def actualOldWholeSiteActualSeedSites432:Finset Y:=
  Finset.univ.biUnion sites

def actualOldWholeSiteRemote432(c:Copy):Bool:=by
  classical
  exact decide (Disjoint (actualOldWholeSiteRemote600Read432 L r R c)
      (actualOldWholeSiteActualSeedSites432 sites) ∧
    ∀e∈R.nonTree c,actualFrozenLink sites L r tree e=false)

theorem actualOldWholeSiteRemote_seedAvoidance432(c:Copy)
    (h:actualOldWholeSiteRemote432 L sites r tree R c=true):
    Disjoint (actualOldWholeSiteRemote600Read432 L r R c)
      (actualOldWholeSiteActualSeedSites432 sites):=by
  exact (of_decide_eq_true h).1

theorem actualOldWholeSiteRemote_noFrozen432(c:Copy)
    (h:actualOldWholeSiteRemote432 L sites r tree R c=true):
    ∀e∈R.nonTree c,actualFrozenLink sites L r tree e=false:=
  (of_decide_eq_true h).2

/-- Remoteness may fail by an actual seed site in the complete
query neighborhood or by an actual frozen coordinate. The
original frozen-owner within 11r receipt turns the latter into
one real seed hit in the same true graph; no new dummy seed. -/
theorem actualOldWholeSiteRemoteFailed432(c:Copy)
    (h:actualOldWholeSiteRemote432 L sites r tree R c=false)
    (hf:∀e∈R.nonTree c,actualFrozenLink sites L r tree e=true→
       ∃s:Seed,∃x∈sites s,x∈actualOldWholeSiteRemote600Read432 L r R c):
    ∃s:Seed,∃x∈sites s,x∈actualOldWholeSiteRemote600Read432 L r R c:=by
  classical
  by_contra hh
  apply Bool.false_ne_true
  rw [←h]
  apply decide_eq_true
  constructor
  · rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨s,hs,hxs⟩:=Finset.mem_biUnion.mp hy
    exact hh ⟨s,x,hxs,hx⟩
  · intro e he
    cases hfr:actualFrozenLink sites L r tree e
    · rfl
    · exact (hh (hf e he hfr)).elim

/-- Rebind only the original remote/variant decision to the
actual tested geometry. Base supplies genuine prior E/K read
supports and physical guards, not a selected numerical zero.
The selected alternative bit exists only in the remote
principal/companion split; failed remote has the sole raw term. -/
def actualOldWholeSitePhysicalGuardGeometry432
    (base:ActualOldOccupiedPriorGuardGeometry432 A mult (K:=K))
    (chooseCompanion:Copy→Bool):
    ActualOldOccupiedPriorGuardGeometry432 A mult (K:=K):=
  {base with
    remote:=actualOldWholeSiteRemote432 L sites r tree R,
    variant:=fun c=>if actualOldWholeSiteRemote432 L sites r tree R c then
      if chooseCompanion c then .companion else .principal else .raw,
    valid:=by intro c;cases h:actualOldWholeSiteRemote432 L sites r tree R c <;>
      simp [h,actualOldOccupiedEVariantValid432] <;> split <;> simp [actualOldOccupiedEVariantValid432,h]}

end
end Step17Source.Occupied.Marked
