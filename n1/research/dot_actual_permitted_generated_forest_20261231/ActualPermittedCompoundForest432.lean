import ActualPermittedCompoundTreePath432
import ActualPermittedTreeGaugeMap432
import ActualFirstTreeRootCaseFromCompound432

/-! Exact generated genuine first compound physical forest from
fixed hard coordinate-order channel and actual MID block tags.
The paths are actual unique tree routes, not arbitrary auxiliary
repair forests. The proof establishes its physical root and
literal prefix certificates consumed by measured determinant. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
variable (N M:ℕ+) (L:ℕ)

def actualPermittedCompoundRoot432 (cutN:Paper.Lattice N)(x:Paper.Lattice (N*2)):
    Paper.Lattice (N*2):=
  Paper.fineSite (actualPermittedMIDTreeRoot432 N M L cutN (hardMidParent N x))

def actualPermittedCompoundRoute432 (hL:0<L)(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (x:Paper.Lattice (N*2)):List Step:=
  let m:=hardMidParent N x
  actualCompoundFullRoute432 N hardTag
    (actualPermittedMIDTreeRoot432 N M L cutN m) none
    (actualPermittedMIDTreeRoute432 N M L hL cutN midTag m)
    (actualHardCellBits432 N x)

theorem actualPermittedCompoundRouteEnd432
    (hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (x:Paper.Lattice (N*2)):
    actualOccupiedPaperRouteEnd (actualPermittedCompoundRoot432 N M L cutN x)
      (actualPermittedCompoundRoute432 N M L hL cutN hardTag midTag x)=x:=by
  unfold actualPermittedCompoundRoot432 actualPermittedCompoundRoute432
  dsimp
  rw [←actualHardCellEncodeZero432,←show actualHardEntryBits432 none=0 from rfl,
    actualCompoundFullRouteEnd432,
    actualPermittedMIDTreeRouteEnd432 N M L hL hNM]
  exact actualHardCellDecodeEncode432 N x

theorem actualPermittedCompoundRootPath432
    (hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (x:Paper.Lattice (N*2))(hx:actualPermittedCompoundRoot432 N M L cutN x=x):
    actualPermittedCompoundRoute432 N M L hL cutN hardTag midTag x=[]:=by
  let u:=actualMIDCellParent432 N M L cutN (hardMidParent N x)
  have hx':x=Paper.fineSite (actualFirstMIDRootGrid432 N M L cutN u):=hx.symm
  have hm:=actualPermittedMIDTreeOnRoot432 N M L hL hNM cutN midTag u
  unfold actualPermittedCompoundRoute432
  dsimp
  rw [hx',hardMidParent_fineSite,hm.1,hm.2,
    ←actualHardCellEncodeZero432 N (actualFirstMIDRootGrid432 N M L cutN u),
    actualHardCellEncodeBits432]
  simp [actualCompoundFullRoute432,actualCompoundThrough432,actualCompoundEndEntry432,
    actualOccupiedPaperRouteEnd,actualHardEntryRoute432,actualHardLocalRouteZero432]

/-- Exact actual generated tree at fixed hard channel and chosen
ordinary MID tag. No independent per-site path generation. -/
def actualPermittedCompoundForest432
    (hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M):
    ActualStationaryPaperTree (N*2) where
  root:=actualPermittedCompoundRoot432 N M L cutN
  route:=actualPermittedCompoundRoute432 N M L hL cutN hardTag midTag
  endpoint:=actualPermittedCompoundRouteEnd432 N M L hL hNM cutN hardTag midTag
  root_path:=actualPermittedCompoundRootPath432 N M L hL hNM cutN hardTag midTag

/-- Actual compound forest root is exactly the original
hardMidParent→native centered parent and actual odd final root. -/
theorem actualPermittedCompoundForestTrueParent432
    (hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M):
    ActualFirstHardTreeParentReceipt432 (M:=M) L cutN
      (actualPermittedCompoundForest432 N M L hL hNM cutN hardTag midTag):=by
  intro x
  unfold actualPermittedCompoundForest432 actualPermittedCompoundRoot432
    actualPermittedMIDTreeRoot432 actualMIDCellParent432
    actualFirstCenteredCompoundParent432 compoundNativeParent
  exact actualFirstRawRootGridRebind432 N M L cutN _

/-- Every prefix of an actual full compound root route is the
generated root route of its exact endpoint, with SAME physical
root. This handles intermediate first-half and second-link sites
without rotating the even-cell parent or dropping numerical
path labels. -/
theorem actualPermittedCompoundForestWholePrefix432
    (hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M)
    (x:Paper.Lattice (N*2))(k:ℕ):
    let T:=actualPermittedCompoundForest432 N M L hL hNM cutN hardTag midTag
    let p:=(T.route x).take k
    let y:=actualOccupiedPaperRouteEnd (T.root x) p
    T.root y=T.root x ∧ T.route y=p:=by
  let m:=hardMidParent N x
  let m0:=actualPermittedMIDTreeRoot432 N M L cutN m
  let p:=actualPermittedMIDTreeRoute432 N M L hL cutN midTag m
  let ε:=actualHardCellBits432 N x
  let q:=actualCompoundFullRoute432 N hardTag m0 none p ε
  let y:=actualOccupiedPaperRouteEnd (Paper.fineSite m0) (q.take k)
  obtain ⟨j,hj,ε',hpre⟩:=actualCompoundFullRoutePrefixDecomp432 N hardTag m0 none p ε k
  let m':=actualOccupiedPaperRouteEnd m0 (p.take j)
  have hy:y=actualHardCellEncode432 N m' ε':=by
    unfold y q
    rw [hpre,←actualHardCellEncodeZero432,←show actualHardEntryBits432 none=0 from rfl,
      actualCompoundFullRouteEnd432]
  have hm:=actualPermittedMIDTreeWholePrefix432 N M L hL hNM cutN midTag m j
  have hmroot:actualPermittedMIDTreeRoot432 N M L cutN m'=m0:=hm.1
  have hmroute:actualPermittedMIDTreeRoute432 N M L hL cutN midTag m'=p.take j:=hm.2
  change actualPermittedCompoundRoot432 N M L cutN y=
      Paper.fineSite m0 ∧ actualPermittedCompoundRoute432 N M L hL cutN hardTag midTag y=q.take k
  rw [hy]
  constructor
  · unfold actualPermittedCompoundRoot432
    rw [actualHardCellEncodeParent432,hmroot]
  · unfold actualPermittedCompoundRoute432
    dsimp
    rw [actualHardCellEncodeParent432,actualHardCellEncodeBits432,hmroot,hmroute]
    exact hpre.symm

/-- Every literal stored read occurrence has an actual ordered
prefix and signed step. Repeats retained; no numerical path
deduplication or inference from geometric hull. -/
theorem actualPhysicalReadOccurrence432 {K:ℕ+}
    (x:Paper.Lattice K)(p:List Step)(e:ActualStationaryLink K)
    (he:e∈actualOccupiedPaperReadList x p):
    ∃a b:List Step,∃s:Step,p=a++s::b ∧
      e=actualOccupiedPaperPositiveRead (actualOccupiedPaperRouteEnd x a) s:=by
  induction p generalizing x with
  | nil=>simp [actualOccupiedPaperReadList] at he
  | cons s p ih=>
    simp only [actualOccupiedPaperReadList,List.mem_cons] at he
    rcases he with he|he
    · exact ⟨[],p,s,rfl,he⟩
    · obtain ⟨a,b,t,hp,he⟩:=ih (actualOccupiedPaperEnd x s) he
      exact ⟨s::a,b,t,by simp [hp],by simpa [actualOccupiedPaperRouteEnd] using he⟩

/-- Generated actual compound forest satisfies the physical
forward/reverse prefix certificate on its own complete stored
tree-link roster. Derived from actual full path prefix property,
not a presumed arbitrary forest record or rank argument. -/
theorem actualPermittedCompoundForestPrefix432
    (hL:0<L)(hNM:N.val=L*M.val)(cutN:Paper.Lattice N)
    (hardTag:ActualFixedHardTreeTag432 N)(midTag:ActualPermittedMIDTreeTag432 M):
    ActualPermittedTreePrefix432
      (actualPermittedCompoundForest432 N M L hL hNM cutN hardTag midTag):=by
  let T:=actualPermittedCompoundForest432 N M L hL hNM cutN hardTag midTag
  intro e he
  unfold actualOrdinaryStationaryTreeLinks at he
  obtain ⟨x,hx,he⟩:=Finset.mem_biUnion.mp he
  obtain ⟨a,b,s,hp,he⟩:=actualPhysicalReadOccurrence432 (T.root x) (T.route x) e
    (List.mem_toFinset.mp he)
  let y:=actualOccupiedPaperRouteEnd (T.root x) a
  let z:=actualOccupiedPaperEnd y s
  have hpa:(T.route x).take a.length=a:=by rw [hp]; simp
  have hpb:(T.route x).take (a.length+1)=a++[s]:=by rw [hp,List.take_append]; simp
  have h1:=actualPermittedCompoundForestWholePrefix432 N M L hL hNM cutN hardTag midTag x a.length
  have h2:=actualPermittedCompoundForestWholePrefix432 N M L hL hNM cutN hardTag midTag x (a.length+1)
  change T.root (actualOccupiedPaperRouteEnd (T.root x) ((T.route x).take a.length))=T.root x ∧
    T.route (actualOccupiedPaperRouteEnd (T.root x) ((T.route x).take a.length))=(T.route x).take a.length at h1
  change T.root (actualOccupiedPaperRouteEnd (T.root x) ((T.route x).take (a.length+1)))=T.root x ∧
    T.route (actualOccupiedPaperRouteEnd (T.root x) ((T.route x).take (a.length+1)))=(T.route x).take (a.length+1) at h2
  rw [hpa] at h1
  rw [hpb,actualReferencePhysicalRouteAppend432] at h2
  change T.root y=T.root x ∧ T.route y=a at h1
  change T.root z=T.root x ∧ T.route z=a++[s] at h2
  rcases s with i|i
  · change e=(y,i) at he
    rw [he]
    exact ⟨h1.1.trans h2.1.symm,Or.inl (h2.2.trans (by rw [h1.2]))⟩
  · change e=(z,i) at he
    have hz:actualOccupiedPaperEnd z (.inl i)=y:=by
      simp [z,actualOccupiedPaperEnd]
    rw [he]
    dsimp only
    rw [hz]
    exact ⟨h2.1.trans h1.1.symm,Or.inr (h2.2.trans (by rw [h1.2]))⟩

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualPermittedCompoundForestTrueParent432
#print axioms Step17Source.Occupied.HardTwo.actualPermittedCompoundForestWholePrefix432

#print axioms Step17Source.Occupied.HardTwo.actualPermittedCompoundForestPrefix432
