import ActualSelectedUsedCoordinateMarginal432

/-! Literal finite Lemma 11.1 selected factor occurrence partition.
The input is one already chosen physical sector and its numbered
local-factor choices, not all possible factors. Actual K labels and
required seed-owner B products are retained even if zero. Optional
suppressed q/alternative decisions live in the selected decorated
support. This module partitions the actual selected roster, retaining
identities, rather than collapsing components with equal numbers. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable (N M:ℕ+) (L:ℕ)(cutN:Paper.Lattice N)

/-- Disjoint banks of literal numbered seed owners, selected incoming
K records, and optional physical factor keys. A selected key stores
its exclusive actual variant in its factor/support record, never as
another independent optional key. -/
abbrev ActualGasFactorKey (Seed K Optional : Type) := Seed ⊕ (K ⊕ Optional)

variable {Seed K Optional : Type}
variable [DecidableEq Seed][DecidableEq K][DecidableEq Optional]

structure ActualFiniteGasSelection where
  mandatorySeed:Finset Seed
  incomingK:Finset K
  optional:Finset Optional

def actualGasSelectedBank (S:ActualFiniteGasSelection (Seed:=Seed) (K:=K) (Optional:=Optional)):
    Finset (ActualGasFactorKey Seed K Optional):=
  S.mandatorySeed.image Sum.inl ∪
    (S.incomingK.image (fun k=>Sum.inr (Sum.inl k)) ∪
     S.optional.image (fun k=>Sum.inr (Sum.inr k)))

variable (S:ActualFiniteGasSelection (Seed:=Seed) (K:=K) (Optional:=Optional))
abbrev ActualSelectedGasKey:= {k // k∈actualGasSelectedBank S}
variable (D:ActualSelectedGasKey S→ActualOutputDecoratedRead N M)

/-- The actual connected component containing a selected occurrence,
as a finite SET OF NUMBERED SELECTED RECORDS. Distinct records with
equal support/weight are not merged into a single record. -/
def actualSelectedGasComponent (i:ActualSelectedGasKey S):Finset (ActualSelectedGasKey S):=by
  classical
  exact Finset.univ.filter (fun j=>(actualProjectedDecoratedComponents N M L cutN D).Reachable i j)

theorem actualSelectedGasComponent_mem (i j:ActualSelectedGasKey S):
    j∈actualSelectedGasComponent N M L cutN S D i↔
      (actualProjectedDecoratedComponents N M L cutN D).Reachable i j:=by
  classical
  simp [actualSelectedGasComponent]

theorem actualSelectedGasComponent_self (i:ActualSelectedGasKey S):
    i∈actualSelectedGasComponent N M L cutN S D i:=
  (actualSelectedGasComponent_mem N M L cutN S D i i).mpr (SimpleGraph.Reachable.refl i)

theorem actualSelectedGasComponent_eq (i j:ActualSelectedGasKey S)
    (h:(actualProjectedDecoratedComponents N M L cutN D).Reachable i j):
    actualSelectedGasComponent N M L cutN S D i=actualSelectedGasComponent N M L cutN S D j:=by
  ext k
  rw [actualSelectedGasComponent_mem,actualSelectedGasComponent_mem]
  constructor
  · exact fun hk=>h.symm.trans hk
  · exact fun hk=>h.trans hk

/-- Actual finite family of component record sets (one copy of each
graph class), not a family of distinct supports or coefficients. -/
def actualSelectedGasComponents:Finset (Finset (ActualSelectedGasKey S)):=by
  classical
  exact Finset.univ.image (actualSelectedGasComponent N M L cutN S D)

theorem actualSelectedGasComponentFamily_mem (A:Finset (ActualSelectedGasKey S)):
    A∈actualSelectedGasComponents N M L cutN S D ↔
    ∃i,A=actualSelectedGasComponent N M L cutN S D i:=by
  classical
  simp [actualSelectedGasComponents,eq_comm]

theorem actualSelectedGasComponents_nonempty (A:Finset (ActualSelectedGasKey S))
    (hA:A∈actualSelectedGasComponents N M L cutN S D):A.Nonempty:=by
  obtain ⟨i,rfl⟩:=(actualSelectedGasComponentFamily_mem N M L cutN S D A).mp hA
  exact ⟨i,actualSelectedGasComponent_self N M L cutN S D i⟩

theorem actualSelectedGasComponents_cover (i:ActualSelectedGasKey S):
    ∃A∈actualSelectedGasComponents N M L cutN S D,i∈A:=by
  refine ⟨actualSelectedGasComponent N M L cutN S D i,?_,actualSelectedGasComponent_self N M L cutN S D i⟩
  exact (actualSelectedGasComponentFamily_mem N M L cutN S D _).mpr ⟨i,rfl⟩

/-- Actual graph component support union, leaving final fixed-W-only
read halo outside as required by original support table. -/
def actualSelectedGasComponentSupport (A:Finset (ActualSelectedGasKey S)):
    Finset (NativeSite M.val):=
  A.biUnion (fun i=>projectedDecoratedSupport N M L cutN (D i))

theorem actualSelectedGasComponents_disjointSupport
    (A B:Finset (ActualSelectedGasKey S))
    (hA:A∈actualSelectedGasComponents N M L cutN S D)
    (hB:B∈actualSelectedGasComponents N M L cutN S D)(hne:A≠B):
    Disjoint (actualSelectedGasComponentSupport N M L cutN S D A)
      (actualSelectedGasComponentSupport N M L cutN S D B):=by
  classical
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨i,rfl⟩:=(actualSelectedGasComponentFamily_mem N M L cutN S D A).mp hA
  obtain ⟨j,rfl⟩:=(actualSelectedGasComponentFamily_mem N M L cutN S D B).mp hB
  obtain ⟨a,ha,hxa⟩:=Finset.mem_biUnion.mp hx
  obtain ⟨b,hb,hxb⟩:=Finset.mem_biUnion.mp hy
  have hi:=(actualSelectedGasComponent_mem N M L cutN S D i a).mp ha
  have hj:=(actualSelectedGasComponent_mem N M L cutN S D j b).mp hb
  have hab:=actualProjectedSharedRead_join N M L cutN D a b x hxa hxb
  exact hne (actualSelectedGasComponent_eq N M L cutN S D i j (hi.trans (hab.trans hj.symm)))

/-- Every selected occurrence belongs to exactly one actual class.
Even an empty geometric support record still has its own class. -/
theorem actualSelectedGasComponents_unique
    (A B:Finset (ActualSelectedGasKey S))
    (hA:A∈actualSelectedGasComponents N M L cutN S D)
    (hB:B∈actualSelectedGasComponents N M L cutN S D)
    (i:ActualSelectedGasKey S)(ha:i∈A)(hb:i∈B):A=B:=by
  obtain ⟨a,rfl⟩:=(actualSelectedGasComponentFamily_mem N M L cutN S D A).mp hA
  obtain ⟨b,rfl⟩:=(actualSelectedGasComponentFamily_mem N M L cutN S D B).mp hB
  exact actualSelectedGasComponent_eq N M L cutN S D a b
    (((actualSelectedGasComponent_mem N M L cutN S D a i).mp ha).trans
      ((actualSelectedGasComponent_mem N M L cutN S D b i).mp hb).symm)

/-- Actual local flags attached to graph component; fixed-W read halo
must be restored when this output record becomes next input. -/
def actualSelectedGasComponentFlags (Bad:Finset (NativeSite M.val))
    (A:Finset (ActualSelectedGasKey S)):Finset (NativeSite M.val):=
  Bad∩actualSelectedGasComponentSupport N M L cutN S D A

/-- Exact partition of the literal selected occurrence bank. -/
theorem actualSelectedGasComponents_union:
    (actualSelectedGasComponents N M L cutN S D).biUnion id=Finset.univ:=by
  classical
  ext i
  constructor
  · intro _; exact Finset.mem_univ _
  · intro _
    obtain ⟨A,hA,hi⟩:=actualSelectedGasComponents_cover N M L cutN S D i
    exact Finset.mem_biUnion.mpr ⟨A,hA,hi⟩

/-- Before physical integration, the even coefficient algebra product
is exactly regrouped by the ACTUAL graph partition. This identity
does not replace one selected Gaussian integral by independent laws;
the disjoint covariance/mean/Haar/tag source supplies that next. -/
theorem actualSelectedGasComponentProduct {A:Type*}[CommMonoid A]
    (factor:ActualSelectedGasKey S→A):
    (∏C∈actualSelectedGasComponents N M L cutN S D,∏i∈C,factor i)=
    ∏i:ActualSelectedGasKey S,factor i:=by
  classical
  rw [←actualSelectedGasComponents_union N M L cutN S D]
  symm
  apply Finset.prod_biUnion
  intro C hC E hE hne
  apply Finset.disjoint_left.mpr
  intro i hi he
  exact hne (actualSelectedGasComponents_unique N M L cutN S D C E hC hE i hi he)

/-- Every actual output flag comes from its own required seed product,
hence the union of attached component flags is exactly Bad(V). No
component without a mandatory seed can acquire a flag unless the
complete support actually intersects that flag. -/
theorem actualSelectedGasComponentFlags_cover
    (Bad:Finset (NativeSite M.val))
    (hBad:∀x∈Bad,∃i:ActualSelectedGasKey S,
      x∈projectedDecoratedSupport N M L cutN (D i)):
    (actualSelectedGasComponents N M L cutN S D).biUnion
      (actualSelectedGasComponentFlags N M L cutN S D Bad)=Bad:=by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨A,hA,hxA⟩:=Finset.mem_biUnion.mp hx
    exact (Finset.mem_inter.mp hxA).1
  · intro hx
    obtain ⟨i,hi⟩:=hBad x hx
    obtain ⟨A,hA,hiA⟩:=actualSelectedGasComponents_cover N M L cutN S D i
    apply Finset.mem_biUnion.mpr
    refine ⟨A,hA,Finset.mem_inter.mpr ⟨hx,?_⟩⟩
    exact Finset.mem_biUnion.mpr ⟨i,hiA,hi⟩

/-- Literal recorded output flags ONLY on an actual required B owner.
No separate arbitrary directly selected flag label. -/
def actualSelectedGasRecordFlags (seedFlags:Seed→Finset (NativeSite M.val))
    (i:ActualSelectedGasKey S):Finset (NativeSite M.val):=
  match i.1 with
  | .inl a=>seedFlags a
  | .inr _=>∅

def actualSelectedGasRecordedFlags (seedFlags:Seed→Finset (NativeSite M.val))
    (A:Finset (ActualSelectedGasKey S)):Finset (NativeSite M.val):=
  A.biUnion (actualSelectedGasRecordFlags M S seedFlags)

/-- Exact original final flag equality, from the actual mandatory
B-assigned physical output seed list. A component without B must then
have no output flags. The flag predicate creates no overlap halo at
this step, since its only new data are fixed-W. -/
theorem actualSelectedGasRecordedFlags_exact
    (Bad:Finset (NativeSite M.val))(seedFlags:Seed→Finset (NativeSite M.val))
    (hRecorded:∀i:ActualSelectedGasKey S,∀x∈actualSelectedGasRecordFlags M S seedFlags i,
      x∈Bad ∧ x∈projectedDecoratedSupport N M L cutN (D i))
    (hRequired:∀x∈Bad,∃i:ActualSelectedGasKey S,
      x∈actualSelectedGasRecordFlags M S seedFlags i)
    (A:Finset (ActualSelectedGasKey S))
    (hA:A∈actualSelectedGasComponents N M L cutN S D):
    actualSelectedGasRecordedFlags M S seedFlags A=
      actualSelectedGasComponentFlags N M L cutN S D Bad A:=by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,hr⟩:=Finset.mem_biUnion.mp hx
    obtain ⟨hb,hs⟩:=hRecorded i x hr
    exact Finset.mem_inter.mpr ⟨hb,Finset.mem_biUnion.mpr ⟨i,hi,hs⟩⟩
  · intro hx
    obtain ⟨hb,hs⟩:=Finset.mem_inter.mp hx
    obtain ⟨i,hi,hsi⟩:=Finset.mem_biUnion.mp hs
    obtain ⟨j,hj⟩:=hRequired x hb
    have hsj:=(hRecorded j x hj).2
    obtain ⟨a,rfl⟩:=(actualSelectedGasComponentFamily_mem N M L cutN S D A).mp hA
    have hai:=(actualSelectedGasComponent_mem N M L cutN S D a i).mp hi
    have hij:=actualProjectedSharedRead_join N M L cutN D i j x hsi hsj
    exact Finset.mem_biUnion.mpr ⟨j,
      (actualSelectedGasComponent_mem N M L cutN S D a j).mpr (hai.trans hij),hj⟩

/-- Reassembly uniqueness: a direct finite local-label family gives
an owner p on its assembled actual selected occurrence roster.
If each direct class is connected and complete projected supports are
disjoint, it is EXACTLY the graph class partition; this is the converse
geometric half of Lemma 11.1. Actual cross-family selection compatibility
(K original overlap/variants/seed owner eligibility) is checked before
this step, not inferred from numeric factor values. -/
def actualDirectClass {C : Type}(p:ActualSelectedGasKey S→C)(c:C):
    Finset (ActualSelectedGasKey S):=by
  classical
  exact Finset.univ.filter (fun i=>p i=c)

theorem actualDirectGasReachability {C : Type}(p:ActualSelectedGasKey S→C)
    (hConn:∀i j,p i=p j→(actualProjectedDecoratedComponents N M L cutN D).Reachable i j)
    (hDisj:∀c d,c≠d→Disjoint
      (actualSelectedGasComponentSupport N M L cutN S D (actualDirectClass S p c))
      (actualSelectedGasComponentSupport N M L cutN S D (actualDirectClass S p d))):
    ∀i j,p i=p j↔(actualProjectedDecoratedComponents N M L cutN D).Reachable i j:=by
  classical
  let supp:=fun i:ActualSelectedGasKey S=>projectedDecoratedSupport N M L cutN (D i)
  apply XuGap.mixedPackingPartitionUnique944 supp p hConn
  intro c d hne
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨i,hi,hsi⟩:=hx
  obtain ⟨j,hj,hsj⟩:=hy
  exact (Finset.disjoint_left.mp (hDisj c d hne))
    (Finset.mem_biUnion.mpr ⟨i,by simp [actualDirectClass,hi],hsi⟩)
    (Finset.mem_biUnion.mpr ⟨j,by simp [actualDirectClass,hj],hsj⟩)

theorem actualDirectGasClass_eq {C : Type}(p:ActualSelectedGasKey S→C)
    (hp:∀i j,p i=p j↔(actualProjectedDecoratedComponents N M L cutN D).Reachable i j)
    (i:ActualSelectedGasKey S):
    actualDirectClass S p (p i)=actualSelectedGasComponent N M L cutN S D i:=by
  classical
  ext j
  rw [actualSelectedGasComponent_mem]
  simp [actualDirectClass,eq_comm,hp]

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualSelectedGasComponent_eq
#print axioms Step17Source.Occupied.HardTwo.actualSelectedGasComponents_cover
#print axioms Step17Source.Occupied.HardTwo.actualSelectedGasComponents_disjointSupport
#print axioms Step17Source.Occupied.HardTwo.actualSelectedGasComponents_unique
