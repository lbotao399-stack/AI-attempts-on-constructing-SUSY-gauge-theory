import B7ActualOldWholeSiteCompleteFreezeRemote432
import B7ActualOldComponentExplicitUsedMarginal432

/-! Actual §11.6 SAME complete regular input list for both E
hard and interior profiles. FullRaw is the literal actual
geometric owner's complete possible U-argument roster including
indicator/negative-test reads, before graph/Used construction.
Not the support of a numerical nonzero coefficient. Source-only. -/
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
variable (L:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
variable (FullRaw:Copy→Finset (Link N.val))

def actualOldWholeSiteActualNonTreeInputs432(c:Copy):Finset (Link N.val):=
  (FullRaw c).filter fun e=>tree e=false

def actualOldWholeSiteActualRegularInputs432(c:Copy):Finset (Link N.val):=
  (FullRaw c).filter fun e=>actualActiveLink sites L r tree e=true

/-- Same actual geometric stencil/rectangle, exact complete
possible U arguments determine the non-tree roster. Tree
arguments and offselected proof-only data need not be sampled. -/
def actualOldWholeSiteRemoteFromFullRaw432
    (R:ActualOldWholeSiteRemoteRead432 (N:=N)(M:=M) mult):
    ActualOldWholeSiteRemoteRead432 (N:=N)(M:=M) mult:=
  {R with nonTree:=actualOldWholeSiteActualNonTreeInputs432 tree FullRaw}

theorem actualOldWholeSiteRegularInUsed432
    (Sraw:Finset (Link N.val))(Zreads:Finset I)
    (hUsed:A.used=actualOldComponentCoordinates432 A.w Sraw Zreads)
    (hRaw:∀c,FullRaw c⊆Sraw)(c:Copy)(e:Link N.val)
    (he:e∈actualOldWholeSiteActualRegularInputs432 L sites r tree FullRaw c)
    (i:I)(hi:(A.w.loc i).1=e):i∈A.used:=by
  rw [hUsed]
  apply actualOldComponent_raw_mem432 A.w Sraw Zreads
  rw [hi]
  exact hRaw c (Finset.mem_filter.mp he).1

variable (R:ActualOldWholeSiteRemoteRead432 (N:=N)(M:=M) mult)
local notation "R0"=>actualOldWholeSiteRemoteFromFullRaw432 tree FullRaw R

/-- On true complete remote success all actual non-tree input
links are regular. Their hard/interior list is the SAME full
non-tree argument list, including every required indicator test. -/
theorem actualOldWholeSiteRemoteRegularEqNonTree432(c:Copy)(hr:0≤r)
    (h:actualOldWholeSiteCompleteRemote432 L sites r tree R0 c=true):
    actualOldWholeSiteActualRegularInputs432 L sites r tree FullRaw c=
      actualOldWholeSiteActualNonTreeInputs432 tree FullRaw c:=by
  classical
  have h0:=actualOldWholeSiteCompleteRemoteOldNecessary432 L sites r tree R0 c hr h
  ext e
  constructor
  · intro he
    obtain ⟨ha,hb⟩:=Finset.mem_filter.mp he
    refine Finset.mem_filter.mpr ⟨ha,?_⟩
    have hc:(!tree e && !actualFrozenLink sites L r tree e)=true:=hb
    simpa only [Bool.not_eq_true_eq_eq_false] using (Bool.and_eq_true_iff.mp hc).1
  · intro he
    obtain ⟨ha,hb⟩:=Finset.mem_filter.mp he
    have hfr:=actualOldWholeSiteRemote_noFrozen432 L sites r tree R0 c h0 e he
    exact Finset.mem_filter.mpr ⟨ha,by simp [actualActiveLink,hb,hfr]⟩

/-- The actual literal previous emitted E's own support is retained,
all complete physical decorated U-argument profiles and original
remote branch come from this new full read roster. K remains same
actual already merged flagged source. Offselected E-copy reads
may be empty only with genuine no occurrence receipt. -/
def actualOldWholeSiteCompleteGuardFromFullRaw432
    (base:ActualOldOccupiedPriorGuardGeometry432 A mult (K:=K))
    (Sraw:Finset (Link N.val))(Zreads:Finset I)
    (hUsed:A.used=actualOldComponentCoordinates432 A.w Sraw Zreads)
    (hRaw:∀c,FullRaw c⊆Sraw)(chooseCompanion:Copy→Bool):
    ActualOldOccupiedPriorGuardGeometry432 A mult (K:=K):=
  {base with
    Ehard:=actualOldWholeSiteActualRegularInputs432 L sites r tree FullRaw,
    Eint:=actualOldWholeSiteActualRegularInputs432 L sites r tree FullRaw,
    EhardUsed:=actualOldWholeSiteRegularInUsed432 A mult L sites r tree FullRaw Sraw Zreads hUsed hRaw,
    EintUsed:=actualOldWholeSiteRegularInUsed432 A mult L sites r tree FullRaw Sraw Zreads hUsed hRaw,
    remote:=actualOldWholeSiteCompleteRemote432 L sites r tree R0,
    variant:=fun c=>if actualOldWholeSiteCompleteRemote432 L sites r tree R0 c then
      if chooseCompanion c then .companion else .principal else .raw,
    valid:=by intro c;cases h:actualOldWholeSiteCompleteRemote432 L sites r tree R0 c <;>
      simp [h,actualOldOccupiedEVariantValid432] <;> split <;> simp [actualOldOccupiedEVariantValid432,h]}

end
end Step17Source.Occupied.Marked
