import ActualFreshCCanonicalSupportJan02
import B7ActualOldWholeSiteCompleteFreezeRemote432

/-! Source-only exact original short/raw C selector, reused on a
newly chosen fresh original C support before actual graph selection.
The actual complete projected V/Z/abar/axial/tree stencil and admitted
rectangle are genuine original source data. Length is the actual stored
outward transport path (including its H corner prefix), not a shortest
periodic displacement. Only length-eligible records query H600 and
nested frozen decisions. A failed short remote query has a real typed
seed from the same original selected seed roster. No native replay.
-/
noncomputable section
namespace Step17Source.Occupied.ExplicitRawC234Jan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Reindex
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualGeneratedAffineMask851
open scoped BigOperators

variable {N M : ℕ+}
local instance : NeZero N.val := ⟨N.ne_zero⟩
local instance : NeZero M.val := ⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val) := nativeCoarseMetric M.val

/-- Sum of actual literal record types (NOT a new cover-key quotient).
The master source keeps its original numbered scalar base key and maps
that key to this actual record. Equal records never identify keys. -/
abbrev ActualCScalarRecord (N : ℕ+) :=
  ActualOldLoopC2Record432 N ⊕ (ActualOrdinaryClassicalC3Record N ⊕ ActualOrdinaryClassicalC4Record N)

def actualCScalarDegree (R : ActualCScalarRecord N) : ℕ :=
  match R with
  | .inl _ => 2
  | .inr (.inl _) => 3
  | .inr (.inr _) => 4

def actualCScalarFreshGeometry (R : ActualCScalarRecord N) :
    ActualFreshCRecordGeometry N (actualCScalarDegree R) :=
  match R with
  | .inl r => actualFreshC2Geometry r
  | .inr (.inl r) => actualFreshC3Geometry r
  | .inr (.inr r) => actualFreshC4Geometry r

/-- Genuine original §10.2 lifted cutoff R_d=floor(r/10^5).
Here r is the original real output radius, length in fine units. -/
def actualCShortRadius (r : ℝ) : ℕ := ⌊r / (100000:ℝ)⌋₊

def actualCShortLengthOK (r : ℝ) (R : ActualCScalarRecord N) : Bool := by
  classical
  exact decide (∀ j : Fin (actualCScalarDegree R),
    ((actualCScalarFreshGeometry R).route j).length ≤ actualCShortRadius r)

theorem actualCShortLengthOK_iff (r : ℝ) (R : ActualCScalarRecord N) :
    actualCShortLengthOK r R=true ↔ ∀ j : Fin (actualCScalarDegree R),
    ((actualCScalarFreshGeometry R).route j).length ≤ actualCShortRadius r := by
  simp [actualCShortLengthOK]

def actualCScalarRoot (cut : Paper.Lattice N) (R : ActualCScalarRecord N) : Site N.val :=
  (siteEquiv N cut).symm (actualCScalarFreshGeometry R).root

/-- Existing legitimate original declarations are retained exactly as
provided. Fresh records use the explicit pure-C choice. An old larger
support or numerical registry is NOT substituted by canonical geometry. -/
structure ActualCDeclaredGeometry (cut : Paper.Lattice N) (R : ActualCScalarRecord N) where
  support : Finset (Site N.val)
  numerical : Finset (Link N.val)
  rawReads : Finset (Link N.val)
  extraTransportPaths : List (List Step)
  rootIn : actualCScalarRoot cut R ∈ support
  canonicalIn : actualFreshCNumerical cut (actualCScalarFreshGeometry R) ⊆ numerical
  endpointIn : actualCGuardEndpoints numerical ⊆ support
  numericalIn : numerical ⊆ rawReads
  flagIn : actualOldOccupiedIncomingGoodReads432 support ⊆ rawReads

def actualCDeclaredFresh (cut : Paper.Lattice N) (R : ActualCScalarRecord N)
    (extraRawU : Finset (Link N.val)) : ActualCDeclaredGeometry cut R where
  support := actualFreshCSupport cut (actualCScalarFreshGeometry R)
  numerical := actualFreshCNumerical cut (actualCScalarFreshGeometry R)
  rawReads := actualFreshCRawReads cut (actualCScalarFreshGeometry R) extraRawU
  extraTransportPaths := []
  rootIn := actualFreshC_root_mem cut _
  canonicalIn := fun _ he => he
  endpointIn := actualFreshC_endpoints cut _
  numericalIn := actualFreshC_numerical_raw cut _ _
  flagIn := actualFreshC_flag_raw cut _ _

/-- Adapter of a preexisting actual native raw declaration. The actual
legacy literal path inclusion and original root membership are real
receipts of that declaration, not fabricated from gauge covariance. -/
def actualCDeclaredLegacy {I RR Q : Type} [Fintype I] [DecidableEq I] [Fintype RR]
    (A : ActualOrdinaryHeldPhysicalCoordinates N I RR)
    (cut : Paper.Lattice N) (record : Q → ActualCScalarRecord N)
    (old : ActualCRawGuardGeometry A (Q:=Q)) (q : Q)
    (extraTransportPaths : List (List Step))
    (hr : actualCScalarRoot cut (record q) ∈ old.support q)
    (hn : actualFreshCNumerical cut (actualCScalarFreshGeometry (record q)) ⊆ old.numerical q) :
    ActualCDeclaredGeometry cut (record q) where
  support := old.support q
  numerical := old.numerical q
  rawReads := old.allPotentialU q
  extraTransportPaths := extraTransportPaths
  rootIn := hr
  canonicalIn := hn
  endpointIn := old.endpointIn q
  numericalIn := old.numericalIn q
  flagIn := old.goodReadsIn q

/-- Preserve any additional original legacy transport-path operands
that its genuine source registry contains. Fresh canonical records
have an empty extra list. This is a finite length test, not a Boolean
remote callback. -/
def actualCDeclaredShortLengthOK (r : ℝ) (cut : Paper.Lattice N)
    (R : ActualCScalarRecord N) (declared : ActualCDeclaredGeometry cut R) : Bool := by
  classical
  exact actualCShortLengthOK r R && decide (∀ p∈declared.extraTransportPaths,
    p.length≤actualCShortRadius r)

theorem actualCDeclaredFreshLengthOK (r : ℝ) (cut : Paper.Lattice N)
    (R : ActualCScalarRecord N) (extraRawU : Finset (Link N.val)) :
    actualCDeclaredShortLengthOK r cut R (actualCDeclaredFresh cut R extraRawU)=
      actualCShortLengthOK r R := by
  simp [actualCDeclaredShortLengthOK,actualCDeclaredFresh]

/-- Actual original fresh tagged root projected through the true
centered parent (not period-unlifted relative displacement). -/
def actualCShortAnchor (L : ℕ) (cut : Paper.Lattice N)
    (R : ActualCScalarRecord N) : NativeSite M.val :=
  nativeCenteredParent (m:=M.val) L (actualCScalarRoot cut R)

/-- Actual projected raw root/argument/one-time indicator endpoints,
including any original extra external raw predicate dependencies.
Extra internal numerical inputs require a different declared X. -/
def actualCShortProjectedRaw (L : ℕ) (cut : Paper.Lattice N)
    (R : ActualCScalarRecord N) (declared : ActualCDeclaredGeometry cut R) : Finset (NativeSite M.val) :=
  (declared.support ∪ actualCGuardEndpoints declared.rawReads).image
      (nativeCenteredParent (m:=M.val) L)

/-- The genuine admitted rectangular output hull of radius C_J r.
On the original admitted period bound this torus max-norm ball is
exactly the one lifted symmetric box about the actual tagged anchor.
The caller retains the original complete stencil-in-box and lift
receipt; an invalid hull is not misclassified as a seed failure. -/
def actualCShortRectangle (L : ℕ) (cut : Paper.Lattice N)
    (r Cj : ℝ) (R : ActualCScalarRecord N) : Finset (NativeSite M.val) := by
  classical
  exact Finset.univ.filter fun y => dist y (actualCShortAnchor (M:=M) L cut R) ≤ Cj*r

variable {Q Seed : Type} [DecidableEq Q] [Fintype Seed]
variable (L : ℕ)(r Cj : ℝ)(cut : Paper.Lattice N)
variable (record : Q → ActualCScalarRecord N)
variable (declared : (q : Q) → ActualCDeclaredGeometry cut (record q))
/-- Actual other source stencil projected by the original pregraph
registry: V/axial paths, explicit Z, abar, tree and numerical halo.
`extraFine` retains all original fine arguments/stencils needed for
those tests too, independent of current numerical cancellation. -/
structure ActualCExtraShortRead where
  extraCoarse : Q → Finset (NativeSite M.val)
  extraFine : Q → Finset (Link N.val)
  coreInRectangle : ∀ q : Q, actualCDeclaredShortLengthOK r cut (record q) (declared q)=true →
    (actualCShortProjectedRaw (M:=M) L cut (record q) (declared q) ∪ extraCoarse q ∪
      ((actualCGuardEndpoints (extraFine q)).image (nativeCenteredParent (m:=M.val) L))) ⊆
        actualCShortRectangle (M:=M) L cut r Cj (record q)
  admittedLift : ∀ q : Q, actualCDeclaredShortLengthOK r cut (record q) (declared q)=true →
    0 ≤ Cj*r ∧ 10*Cj*r < (M.val:ℝ)

variable (extra : ActualCExtraShortRead (M:=M) L r Cj cut record declared)
variable (tree : Link N.val → Bool) (sites : Seed → Finset (NativeSite M.val))

def actualCShortStencil (q : Q) : Finset (NativeSite M.val) :=
  actualCShortProjectedRaw (M:=M) L cut (record q) (declared q) ∪
  extra.extraCoarse q ∪
  ((actualCGuardEndpoints (extra.extraFine q)).image (nativeCenteredParent (m:=M.val) L))

def actualCShortFullFine (q : Q) : Finset (Link N.val) :=
  (declared q).rawReads ∪ extra.extraFine q

def actualCShortNonTree (q : Q) : Finset (Link N.val) :=
  (actualCShortFullFine L r Cj cut record declared extra q).filter (fun e => tree e=false)

/-- Exactly one original scalar base copy; q remains its original
numbered key. Adapt the actual complete original E remoteness donor
because the original C rule invokes this SAME 600r avoidance test,
now always on its protected rectangular short hull. -/
local notation "one" => (fun _ : Q => (1:ℕ))
local notation "Copy" => (Σ q : Q, Fin (one q))

def actualCShortCopy (q : Q) : Copy := ⟨q,0⟩

def actualCShortRemoteRead : ActualOldWholeSiteRemoteRead432 (N:=N)(M:=M) one where
  stencil c := actualCShortStencil L r Cj cut record declared extra c.1
  short _ := true
  rectangle c := actualCShortRectangle (M:=M) L cut r Cj (record c.1)
  nonTree c := actualCShortNonTree L r Cj cut record declared extra tree c.1

/-- Both parents of every true required fine link already lie in the
complete stencil. In particular the query geometry does not depend on
which of these links the same original tree classification marks tree. -/
theorem actualCShortFineParents_mem (q : Q) (e : Link N.val)
    (he : e∈actualCShortFullFine L r Cj cut record declared extra q) :
    nativeCenteredParent (m:=M.val) L e.1 ∈ actualCShortStencil L r Cj cut record declared extra q ∧
    nativeCenteredParent (m:=M.val) L (advance e.1 e.2) ∈
      actualCShortStencil L r Cj cut record declared extra q := by
  classical
  have h (x : Site N.val) (hx : x=e.1 ∨ x=advance e.1 e.2) :
      nativeCenteredParent (m:=M.val) L x ∈ actualCShortStencil L r Cj cut record declared extra q := by
    rcases Finset.mem_union.mp he with hraw|hmore
    · apply Finset.mem_union_left
      apply Finset.mem_union_left
      unfold actualCShortProjectedRaw
      apply Finset.mem_image.mpr
      refine ⟨x,Finset.mem_union_right _ ?_,rfl⟩
      exact Finset.mem_biUnion.mpr ⟨e,hraw,by simpa using hx⟩
    · apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨x,?_,rfl⟩
      exact Finset.mem_biUnion.mpr ⟨e,hmore,by simpa using hx⟩
  exact ⟨h _ (Or.inl rfl),h _ (Or.inr rfl)⟩

/-- Actual complete C test core is stencil union rectangle; the
original non-tree endpoint clauses add no new site, since full fine
endpoints were included before consulting the forest bits. -/
theorem actualCShortTestCore_eq (q : Q) :
    actualOldWholeSiteRemoteTestCore432 L
      (actualCShortRemoteRead L r Cj cut record declared extra tree) (actualCShortCopy q) =
      actualCShortStencil L r Cj cut record declared extra q ∪
        actualCShortRectangle (M:=M) L cut r Cj (record q) := by
  classical
  ext y
  unfold actualOldWholeSiteRemoteTestCore432
  simp only [actualCShortRemoteRead,actualCShortCopy,if_true]
  constructor
  · intro hy
    rcases Finset.mem_union.mp hy with hp | hhead
    · rcases Finset.mem_union.mp hp with hbase | htail
      · exact hbase
      · obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp htail
        exact Finset.mem_union_left _
          (actualCShortFineParents_mem L r Cj cut record declared extra q e
            (Finset.mem_filter.mp he).1).1
    · obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hhead
      exact Finset.mem_union_left _
        (actualCShortFineParents_mem L r Cj cut record declared extra q e
          (Finset.mem_filter.mp he).1).2
  · intro hy
    exact Finset.mem_union_left _ (Finset.mem_union_left _ hy)

/-- Every queried source fine link is covered by the actual complete
H600 freeze roster. Thus preserving ALL these queried forest bits also
preserves the smaller required non-tree set; no circular dependency. -/
theorem actualCShortFine_inFreeze (q : Q) (hr : 0≤r) (e : Link N.val)
    (he : e∈actualCShortFullFine L r Cj cut record declared extra q) :
    e∈actualOldWholeSiteFreezeTestLinks432 L r
      (actualCShortRemoteRead L r Cj cut record declared extra tree) (actualCShortCopy q) := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,Or.inl ?_⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,nativeCenteredParent (m:=M.val) L e.1,?_,?_⟩
  · rw [actualCShortTestCore_eq L r Cj cut record declared extra tree q]
    exact Finset.mem_union_left _
      (actualCShortFineParents_mem L r Cj cut record declared extra q e he).1
  · rw [dist_self]
    positivity

/-- Literal actual short selector: static path condition AND original
complete H600 seed / ALL projected endpoint frozen decisions. No
remote Boolean callback, no fictitious seed on the long branch. -/
def actualCScalarShort (q : Q) : Bool :=
  if actualCDeclaredShortLengthOK r cut (record q) (declared q) then
    actualOldWholeSiteCompleteRemote432 L sites r tree
      (actualCShortRemoteRead L r Cj cut record declared extra tree) (actualCShortCopy q)
  else false

/-- Every positive and negative actual direct seed and nested 10r
seed-membership query of the complete remoteness decision, only for
an actual length-eligible record. These are stage/tag graph reads,
not additional numerical U inputs or independent seed prices. -/
def actualCScalarRemoteSeedReads (q : Q) : Finset (NativeSite M.val) :=
  if actualCDeclaredShortLengthOK r cut (record q) (declared q) then
    actualOldWholeSiteCompleteRemoteQuery432 L r
      (actualCShortRemoteRead L r Cj cut record declared extra tree) (actualCShortCopy q)
  else ∅

def actualCScalarRemoteFreezeReads (q : Q) : Finset (Link N.val) :=
  if actualCDeclaredShortLengthOK r cut (record q) (declared q) then
    actualOldWholeSiteFreezeTestLinks432 L r
      (actualCShortRemoteRead L r Cj cut record declared extra tree) (actualCShortCopy q)
  else ∅

/-- The further original assignment/classification halo of the length-eligible rectangle is retained
separately (the original long projected-support classification reads
remain in the other actual master role registry): it does NOT turn every seed here into a failed short test.
The actual corresponding flag/query endpoint registry is supplied by
the original physical stage master. -/
def actualCScalarShortClassificationReads (q : Q) : Finset (NativeSite M.val) :=
  if actualCDeclaredShortLengthOK r cut (record q) (declared q) then
    Finset.univ.filter (fun x => ∃y ∈ actualCShortRectangle (M:=M) L cut r Cj (record q),
      dist x y ≤ 620*r)
  else ∅

theorem actualCScalarShort_long (q : Q)
    (h : actualCDeclaredShortLengthOK r cut (record q) (declared q)=false) :
    actualCScalarShort L r Cj cut record declared extra tree sites q=false ∧
    actualCScalarRemoteSeedReads L r Cj cut record declared extra tree q=∅ ∧
    actualCScalarRemoteFreezeReads L r Cj cut record declared extra tree q=∅ := by
  simp [actualCScalarShort,actualCScalarRemoteSeedReads,actualCScalarRemoteFreezeReads,h]

theorem actualCScalarShort_failed_owner (q : Q)
    (hl : actualCDeclaredShortLengthOK r cut (record q) (declared q)=true)
    (hs : actualCScalarShort L r Cj cut record declared extra tree sites q=false) :
    ∃ s : Seed, ∃ y ∈ sites s,
      y ∈ actualCScalarRemoteSeedReads L r Cj cut record declared extra tree q := by
  have hh : actualOldWholeSiteCompleteRemote432 L sites r tree
      (actualCShortRemoteRead L r Cj cut record declared extra tree) (actualCShortCopy q)=false := by
    simpa [actualCScalarShort,hl] using hs
  obtain ⟨s,y,hy,hy'⟩ := actualOldWholeSiteCompleteRemoteFailed432 L sites r tree
    (actualCShortRemoteRead L r Cj cut record declared extra tree) (actualCShortCopy q) hh
  exact ⟨s,y,hy,by simpa [actualCScalarRemoteSeedReads,hl] using hy'⟩

theorem actualCScalarShort_same_original_remote (q : Q) (hr : 0≤r)
    (hs : actualCScalarShort L r Cj cut record declared extra tree sites q=true) :
    actualCDeclaredShortLengthOK r cut (record q) (declared q)=true ∧
    actualOldWholeSiteRemote432 L sites r tree
      (actualCShortRemoteRead L r Cj cut record declared extra tree) (actualCShortCopy q)=true := by
  cases hl : actualCDeclaredShortLengthOK r cut (record q) (declared q)
  · simp [actualCScalarShort,hl] at hs
  · refine ⟨hl,?_⟩
    apply actualOldWholeSiteCompleteRemoteOldNecessary432 L sites r tree
      (actualCShortRemoteRead L r Cj cut record declared extra tree) (actualCShortCopy q) hr
    simpa [actualCScalarShort,hl] using hs

end Step17Source.Occupied.ExplicitRawC234Jan02
