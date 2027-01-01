import ActualOccupiedIncomingRegularCopies432
import OriginalActualRepairInstructionLaw851
import OriginalActualRepairColorLeafLaw851

/-! Original occupied repair instruction ONE FIELD PER LATTICE.
Individual instruction site colors are not product independent:
actual cyclic proper-color law. Complete determination+independence
halo is added to physical support before component partition.
Separated read runs use the strict original normalized cyclic deletion
law, then grouped actual component restrictions (never site Haar). -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeFaceSelectorBall851
  XuGap.ActualRepairInstructionOrbit851 XuGap.ActualRepairColorWord851
open scoped BigOperators
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable {n:ℕ}[NeZero n]
variable {V:Type*}(D:V→ActualOutputDecoratedRead N M)
variable (π:NativeSite n→NativeSite M.val)
variable (reads:V→Finset (NativeSite n))

/-- Actual instruction determination/independence halo in its OWN
physical lattice, before projection. Radius c includes original
3 h_r separation and actual 2 B_rep determination read as needed;
different fine/MID levels use their own lattice metrics. -/
def actualInstructionReadHalo (c:ℕ)(v:V):Finset (NativeSite n):=by
  classical
  exact Finset.univ.filter (fun x=>∃y∈reads v,nativeSupDist x y≤c)

theorem actualInstructionOwnHalo (c:ℕ)(v:V)(x:NativeSite n)(hx:x∈reads v):
    x∈actualInstructionReadHalo reads c v:=by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,x,hx,?_⟩
  rw [XuGap.ActualGeneratedSeedGeometry851.nativeSupSelf]
  exact Nat.zero_le _

/-- Actual distinct graph components imply strict distance separation
of ALL underlying instruction read positions, including both signed
orientations: if x is within c of y, its projected physical site
belongs to BOTH enlarged supports and forces a join. -/
theorem actualInstructionDistinctComponentSeparated (c:ℕ)
    (hHalo:∀v,(actualInstructionReadHalo reads c v).image π⊆
      projectedDecoratedSupport N M L cutN (D v))
    (v u:V)(hne:¬(actualProjectedDecoratedComponents N M L cutN D).Reachable v u)
    (x y:NativeSite n)(hx:x∈reads v)(hy:y∈reads u):
    c<nativeSupDist x y:=by
  by_contra! h
  apply hne
  apply actualProjectedSharedRead_join N M L cutN D v u (π x)
  · exact hHalo v (Finset.mem_image.mpr ⟨x,actualInstructionOwnHalo reads c v x hx,rfl⟩)
  · apply hHalo u
    apply Finset.mem_image.mpr
    refine ⟨x,?_ ,rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy,h⟩

/-- Entire actual grouped read sets rather than individual site tags.
Any two sites in different owner groups are strictly c-separated;
one component against the UNION of all other components has the
same separation, as required by arbitrary grouped marginal law. -/
def actualInstructionComponentReads {C:Type*}[Fintype V]
    (owner:V→C)(c:C):Finset (NativeSite n):=by
  classical
  exact (Finset.univ.filter (fun v=>owner v=c)).biUnion reads

theorem actualInstructionGroupSeparated {C:Type*}[Fintype V]
    (owner:V→C)
    (hp:∀v u,owner v=owner u↔(actualProjectedDecoratedComponents N M L cutN D).Reachable v u)
    (c:ℕ)(hHalo:∀v,(actualInstructionReadHalo reads c v).image π⊆
      projectedDecoratedSupport N M L cutN (D v))
    (a b:C)(hab:a≠b)(x y:NativeSite n)
    (hx:x∈actualInstructionComponentReads reads owner a)
    (hy:y∈actualInstructionComponentReads reads owner b):c<nativeSupDist x y:=by
  classical
  obtain ⟨v,hv,hx⟩:=Finset.mem_biUnion.mp hx
  obtain ⟨u,hu,hy⟩:=Finset.mem_biUnion.mp hy
  have hv':owner v=a:=(Finset.mem_filter.mp hv).2
  have hu':owner u=b:=(Finset.mem_filter.mp hu).2
  apply actualInstructionDistinctComponentSeparated N M L cutN D π reads c hHalo v u _ x y hx hy
  intro h
  exact hab (hv'.symm.trans (((hp v u).mpr h).trans hu'))

/-- A bounded displacement step on the actual underlying torus has
sup distance ≤c. Therefore different components cannot appear in
one contiguous OBSERVED run of that displacement color cycle. -/
theorem actualInstructionNoCrossAdjacent {C:Type*}[Fintype V]
    (owner:V→C)
    (hp:∀v u,owner v=owner u↔(actualProjectedDecoratedComponents N M L cutN D).Reachable v u)
    (c:ℕ)(hHalo:∀v,(actualInstructionReadHalo reads c v).image π⊆
      projectedDecoratedSupport N M L cutN (D v))
    (a b:C)(x:NativeSite n)(d:Index)(hd:∀i,|d i|≤(c:ℤ))
    (hx:x∈actualInstructionComponentReads reads owner a)
    (hy:torusShift x d∈actualInstructionComponentReads reads owner b):a=b:=by
  by_contra hn
  have hs:=actualInstructionGroupSeparated N M L cutN D π reads owner hp c hHalo a b hn _ _ hx hy
  have hb:nativeSupDist x (torusShift x d)≤c:=by
    apply Nat.find_min' (existsRadius x (torusShift x d))
    exact ⟨d,rfl,hd⟩
  omega

/-- The strict existing normalized cycle deletion law gives entire
joint retained run tuple, not merely individual marginal moments.
Complex coefficient tests follow by real and imaginary projections
(no assumption arbitrary observed site colors are independent). -/
theorem actualComplexCyclicLeafTest {q:ℕ}(hq:0<q)(t:GapTree q)
    (f:LeafWords t→ℂ):
    (∑w:Words(q+1),(cycLaw (q+1) w:ℂ)*f (leafRead t (Fin.tail w)))=
      ∑u:LeafWords t,(leafLaw t u:ℂ)*f u:=by
  classical
  apply Complex.ext
  · simpa [Complex.re_sum,Complex.mul_re] using
      actualArbitraryCyclicLeafTest hq t (fun u=>(f u).re)
  · simpa [Complex.im_sum,Complex.mul_im] using
      actualArbitraryCyclicLeafTest hq t (fun u=>(f u).im)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualInstructionDistinctComponentSeparated
#print axioms Step17Source.Occupied.HardTwo.actualInstructionNoCrossAdjacent
#print axioms Step17Source.Occupied.HardTwo.actualComplexCyclicLeafTest
