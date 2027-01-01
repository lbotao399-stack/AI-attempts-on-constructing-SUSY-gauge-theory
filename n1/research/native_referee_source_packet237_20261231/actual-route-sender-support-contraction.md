# Exact native sender-attached graph contraction candidate

Source only, no native replay. Companion to B1-actual-pre-route-sender-attached-support-and-stable-region-root-price-dec31. Exact specialization V=literal selected factor keys, I=literal surviving slot positions, X=projectedDecoratedSupport D original full pre-CAR records, P=actualWickRouteNumericSupport, origin=actualWickRouteOrigin, src=chosen first literal source occurrence. The origin hits attached sender support premise is supplied by actual physical path endpoints and local contact lineage. Original augmented graph reachability EXACTLY equals sender-attached reachability on original factors.

```lean
import ActualChronologicalWickRouteJoin432

noncomputable section
namespace Step17Source.Occupied.Marked.ActualRouteSenderSupportContraction432
open XuGap
open scoped BigOperators
variable {V I X : Type*} [Fintype V][DecidableEq V]
  [Fintype I][DecidableEq I][DecidableEq X]
variable (old : V→Finset X) (paths : I→Finset X)
variable (origin : I→Finset V) (src : I→V)

def senderFiber (v:V):Finset I :=
  Finset.univ.filter (fun i=>src i=v)

def enlarged (v:V):Finset X :=
  old v ∪ (senderFiber src v).biUnion paths

def augmented : V⊕I→Finset X
  | .inl v=>old v
  | .inr i=>paths i ∪ (origin i).biUnion old

def contractOwner : V⊕I→V := Sum.elim id src

local notation "Gext" => mixedPackingGraph944 (enlarged old paths src)
local notation "Gaug" => mixedPackingGraph944 (augmented old paths origin)

theorem old_subset_enlarged (v:V): old v ⊆ enlarged old paths src v :=
  Finset.subset_union_left

theorem path_subset_sender (i:I):
    paths i ⊆ enlarged old paths src (src i) := by
  intro x hx
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨i,by simp [senderFiber],hx⟩)

theorem intersectReachable {W:Type*} (S:W→Finset X) (u v:W)
    (x:X)(hu:x∈S u)(hv:x∈S v):
    (mixedPackingGraph944 S).Reachable u v := by
  classical
  by_cases h:u=v
  · subst v
    exact ⟨SimpleGraph.Walk.nil⟩
  · exact SimpleGraph.Adj.reachable ⟨h,fun hd=>
      (Finset.disjoint_left.mp hd) hu hv⟩

/-- Source-side same-coordinate records meet old sender support;
recipient-side records meet actual numerical path (target endpoint). -/
variable (hSource : ∀i, src i ∈ origin i)
variable (hNonempty : ∀i, (old (src i)).Nonempty)
variable (hOrigin : ∀i v, v∈origin i→∃x, x∈old v ∧
  (x∈old (src i) ∨ x∈paths i))

theorem sourceRouteReach (i:I):Gaug.Reachable (.inl (src i)) (.inr i):=by
  obtain ⟨x,hx⟩:=hNonempty i
  apply intersectReachable (augmented old paths origin) _ _ x hx
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨src i,hSource i,hx⟩)

theorem originReach_sender (i:I)(v:V)(hv:v∈origin i):
    Gext.Reachable (src i) v:=by
  obtain ⟨x,hv',hx⟩:=hOrigin i v hv
  apply intersectReachable (enlarged old paths src) _ _ x _
    (old_subset_enlarged old paths src v hv')
  rcases hx with hx|hx
  · exact old_subset_enlarged old paths src (src i) hx
  · exact path_subset_sender old paths src i hx

/-- Each actual point of augmented node lies in an enlarged original
factor reachable from its contracted owner. -/
theorem augPointWitness (a:V⊕I)(x:X)(hx:x∈augmented old paths origin a):
    ∃v:V,Gext.Reachable (contractOwner src a) v ∧
      x∈enlarged old paths src v:=by
  rcases a with v|i
  · exact ⟨v,⟨SimpleGraph.Walk.nil⟩,old_subset_enlarged old paths src v hx⟩
  · rcases Finset.mem_union.mp hx with hp|ho
    · exact ⟨src i,⟨SimpleGraph.Walk.nil⟩,path_subset_sender old paths src i hp⟩
    · obtain ⟨v,hv,hxv⟩:=Finset.mem_biUnion.mp ho
      exact ⟨v,originReach_sender old paths origin src hOrigin i v hv,
        old_subset_enlarged old paths src v hxv⟩

theorem augAdj_mapsReach {a b:V⊕I}(hab:Gaug.Adj a b):
    Gext.Reachable (contractOwner src a) (contractOwner src b):=by
  classical
  have hh:¬Disjoint (augmented old paths origin a) (augmented old paths origin b):=hab.2
  have he:∃x,x∈augmented old paths origin a∧x∈augmented old paths origin b:=by
    by_contra! h
    exact hh (Finset.disjoint_left.mpr (fun hx hy=>h _ hx hy))
  obtain ⟨x,hxa,hxb⟩:=he
  obtain ⟨v,hv,hxv⟩:=augPointWitness old paths origin src hOrigin a x hxa
  obtain ⟨w,hw,hxw⟩:=augPointWitness old paths origin src hOrigin b x hxb
  exact hv.trans ((intersectReachable (enlarged old paths src) v w x hxv hxw).trans hw.symm)

/-- Conversely each enlarged support point is a point of an augmented
node reachable from the original factor. -/
theorem enlargedPointWitness (v:V)(x:X)(hx:x∈enlarged old paths src v):
    ∃a:V⊕I,Gaug.Reachable (.inl v) a∧x∈augmented old paths origin a:=by
  rcases Finset.mem_union.mp hx with ho|hp
  · exact ⟨.inl v,⟨SimpleGraph.Walk.nil⟩,ho⟩
  · obtain ⟨i,hi,hxi⟩:=Finset.mem_biUnion.mp hp
    have hei:src i=v:=(Finset.mem_filter.mp hi).2
    subst v
    exact ⟨.inr i,sourceRouteReach old paths origin src hSource hNonempty i,
      Finset.mem_union_left _ hxi⟩

theorem extAdj_mapsReach {v w:V}(hvw:Gext.Adj v w):
    Gaug.Reachable (.inl v) (.inl w):=by
  classical
  have hh:¬Disjoint (enlarged old paths src v) (enlarged old paths src w):=hvw.2
  have he:∃x,x∈enlarged old paths src v∧x∈enlarged old paths src w:=by
    by_contra! h
    exact hh (Finset.disjoint_left.mpr (fun hx hy=>h _ hx hy))
  obtain ⟨x,hxv,hxw⟩:=he
  obtain ⟨a,ha,hxa⟩:=enlargedPointWitness old paths origin src hSource hNonempty v x hxv
  obtain ⟨b,hb,hxb⟩:=enlargedPointWitness old paths origin src hSource hNonempty w x hxw
  exact ha.trans ((intersectReachable (augmented old paths origin) a b x hxa hxb).trans hb.symm)

/-- Walk induction for edge map to reachability, allowing contraction
of an edge to same vertex. -/
theorem mapReachable {A B:Type*}(G:SimpleGraph A)(H:SimpleGraph B)(f:A→B)
    (h:∀{a b},G.Adj a b→H.Reachable (f a) (f b))
    {a b:A}(hab:G.Reachable a b):H.Reachable (f a) (f b):=by
  obtain ⟨w⟩:=hab
  induction w with
  | nil=>exact ⟨SimpleGraph.Walk.nil⟩
  | cons e p ih=>exact (h e).trans ih

theorem senderContraction_exact (v w:V):
    Gaug.Reachable (.inl v) (.inl w) ↔ Gext.Reachable v w:=by
  constructor
  · intro h
    exact mapReachable Gaug Gext (contractOwner src)
      (fun e=>augAdj_mapsReach old paths origin src hOrigin e) h
  · intro h
    exact mapReachable Gext Gaug (fun v=>Sum.inl v)
      (fun e=>extAdj_mapsReach old paths origin src hSource hNonempty e) h

end Step17Source.Occupied.Marked.ActualRouteSenderSupportContraction432
```

Actual specialization: src chosen from literal surviving-sign origin (first actual record, not arbitrary global word origin); source record nonempty by true physical anchor. For each route origin v, source-side origin includes same physical unsigned coordinate root as source because actual raw contact/CAR deletion is local δ and original support retained, giving witness old v∩old src even when another letter deletes. Each surviving sign's own lineage is only that coordinate block; unrelated scalar deletions remain separate original records/joins. Do not attach entire global source record bank to each slot. Recipient-side origin of genuine send includes actual target physical slot site, and actual pair numerical route complete P_i includes it; witness old v∩P_i. Open and accept have no recipient. P_i=actualWickRouteNumericSupport includes all read paths, endpoints, windows, negative tests. Row path type must establish source/endpoint support, not assumed intersection of arbitrary path. Thus hOrigin concrete physical disjunction, hSource true own source membership, hNonempty literal actual anchor. Augmented support definitionally matches actualWickAugmentedSupport. Equality of components on original factor vertices follows senderContraction_exact; every route joins sender, no orphan. Actual graph contraction does not count path node as separate independent factor.

Proofreading: Finset.disjoint_left.mpr after by_contra may need intro x hx hy; exact h x hx hy. mixedPackingGraph944.Adj definitional pairs known from earlier route join. For Sum branches use change if reducible augmented/contractOwner not unfolded. Code source-only; no replay.