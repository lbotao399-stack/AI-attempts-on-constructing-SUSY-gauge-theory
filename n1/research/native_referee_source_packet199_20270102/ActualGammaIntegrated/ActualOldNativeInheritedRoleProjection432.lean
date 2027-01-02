import ActualOldNativeSelectedPostRoleCore432
/-! Literal role projection of the SAME selected numbered
physical component that supplies current graph/scalar product.
Old E copies, optional old scalar, final K each have their
original key; mandatory seed and current post-Wick graph/trace
are not inherited letters. An original physical occurrence
ORDER is supplied and filtered without reordering. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open OriginalActualCompletePathMatrix948
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 400000
variable {G E Seed K Optional:Type}[Fintype G][DecidableEq G]
  [Fintype E][DecidableEq E][DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (D SLog:PathMatrix G G)
local instance : Fintype (ActualPostGraphKey D):=by
  letI:∀i j:G,Fintype (D.Path i j):=D.finite
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLog):=by
  letI:∀i:G,Fintype (SLog.Path i i):=fun i=>SLog.finite i i
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLog):=Classical.decEq _
variable (mult:ActualStageExponentKey D SLog E→ℕ)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank

abbrev ActualOldComponentInheritedRole432:Type:=
  (Σe:E,Fin (mult (.inl e)))⊕(Optional⊕K)

/-- Exact projection to original input role. No second copy
of a seed or current graph/closed scalar in this old list. -/
def actualOldComponentInheritedRole432(i:Key):
    Option (ActualOldComponentInheritedRole432 (K:=K) (Optional:=Optional) D SLog mult):=
  match i.1 with
  | .inr (.inl k)=>some (.inr (.inr k))
  | .inr (.inr (.inl u))=>some (.inr (.inl u))
  | .inr (.inr (.inr ⟨.inl e,j⟩))=>some (.inl ⟨e,j⟩)
  | _=>none

/-- A surviving old-role label cannot have two different
actual physical occurrence keys. In particular numbered E
copies stay distinct even when their values agree. -/
def actualOldNativeInheritedRoleRawKey432
    (r:ActualOldComponentInheritedRole432 (K:=K) (Optional:=Optional) D SLog mult):
    ActualGasFactorKey Seed K (ActualOccupiedOptionalKey (Optional:=Optional) mult):=
  match r with
  | .inl ⟨e,j⟩=>.inr (.inr (.inr ⟨.inl e,j⟩))
  | .inr (.inl u)=>.inr (.inr (.inl u))
  | .inr (.inr k)=>.inr (.inl k)

theorem actualOldNativeInheritedRoleRawKeyEq432
    (i:Key)(r:ActualOldComponentInheritedRole432 (K:=K) (Optional:=Optional) D SLog mult)
    (h:actualOldComponentInheritedRole432 D SLog mult Bset Kset O i=some r):
    i.val=actualOldNativeInheritedRoleRawKey432 (Seed:=Seed) D SLog mult r:=by
  rcases i with ⟨i,hi⟩
  unfold actualOldComponentInheritedRole432 at h
  split at h
  · have hr:=Option.some.inj h
    rw [←hr]
    simp_all [actualOldNativeInheritedRoleRawKey432]
  · have hr:=Option.some.inj h
    rw [←hr]
    simp_all [actualOldNativeInheritedRoleRawKey432]
  · have hr:=Option.some.inj h
    rw [←hr]
    simp_all [actualOldNativeInheritedRoleRawKey432]
  · contradiction

theorem actualOldComponentInheritedRole_injectiveSome432
    (i j:Key)(r:ActualOldComponentInheritedRole432 (K:=K) (Optional:=Optional) D SLog mult)
    (hi:actualOldComponentInheritedRole432 D SLog mult Bset Kset O i=some r)
    (hj:actualOldComponentInheritedRole432 D SLog mult Bset Kset O j=some r):i=j:=
  Subtype.ext ((actualOldNativeInheritedRoleRawKeyEq432 D SLog mult Bset Kset O i r hi).trans
    (actualOldNativeInheritedRoleRawKeyEq432 D SLog mult Bset Kset O j r hj).symm)

local notation "Role" => ActualOldComponentInheritedRole432 (K:=K) (Optional:=Optional) D SLog mult
local notation "decode" => actualOldComponentInheritedRole432 D SLog mult Bset Kset O

theorem actualOldComponentInheritedFilter_nodup432 (keys:List Key)(hn:keys.Nodup):
    (keys.filterMap decode).Nodup:=by
  induction keys with
  | nil=>simp
  | cons i rest ih=>
    obtain ⟨hi,hr⟩:=List.nodup_cons.mp hn
    have ht:=ih hr
    cases h:decode i with
    | none=>simpa [List.filterMap_cons,h] using ht
    | some r=>
      simp only [List.filterMap_cons,h]
      apply List.nodup_cons.mpr
      refine ⟨?_,ht⟩
      intro hm
      obtain ⟨j,hj,hjr⟩:=List.mem_filterMap.mp hm
      have he:=actualOldComponentInheritedRole_injectiveSome432 D SLog mult Bset Kset O
        i j r h hjr
      exact hi (he.symm ▸ hj)


end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldComponentInheritedRole_injectiveSome432
#print axioms Step17Source.Occupied.Marked.actualOldComponentInheritedFilter_nodup432
