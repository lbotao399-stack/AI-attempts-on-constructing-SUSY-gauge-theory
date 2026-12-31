import ActualChronologicalHeldPathSource432
import ActualOldChronologicalInheritedExterior432

/-! Literal role projection of the SAME selected numbered
physical component that supplies current graph/scalar product.
Old E copies, optional old scalar, final K each have their
original key; mandatory seed and current post-Wick graph/trace
are not inherited letters. An original physical occurrence
ORDER is supplied and filtered without reordering. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948
noncomputable section
variable {G E Seed K Optional:Type*}[Fintype G][DecidableEq G]
  [Fintype E][DecidableEq E][DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (D SLog:PathMatrix G G)
local instance : Fintype (ActualPostGraphKey D):=by
  letI:∀i j:G,Fintype (D.Path i j):=D.finite i j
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
    Option (ActualOldComponentInheritedRole432 D SLog mult):=
  match i.1 with
  | .inr (.inl k)=>some (.inr (.inr k))
  | .inr (.inr (.inl u))=>some (.inr (.inl u))
  | .inr (.inr (.inr ⟨.inl e,j⟩))=>some (.inl ⟨e,j⟩)
  | _=>none

/-- A surviving old-role label cannot have two different
actual physical occurrence keys. In particular numbered E
copies stay distinct even when their values agree. -/
theorem actualOldComponentInheritedRole_injectiveSome432
    (i j:Key)(r:ActualOldComponentInheritedRole432 D SLog mult)
    (hi:actualOldComponentInheritedRole432 D SLog mult Bset Kset O i=some r)
    (hj:actualOldComponentInheritedRole432 D SLog mult Bset Kset O j=some r):i=j:=by
  apply Subtype.ext
  rcases i with ⟨i,hiMem⟩
  rcases j with ⟨j,hjMem⟩
  unfold actualOldComponentInheritedRole432 at hi hj
  split at hi <;> split at hj <;> simp_all

/-- Same actual selected physical component keys; a permitted
ordering is the genuine registered coefficient order, not
silently an unrelated Fin equiv permutation. -/
variable (N M:ℕ+)(L:ℕ)(cutN:Paper.Lattice N)
variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)

structure ActualOldOrderedComponentKeys432 where
  keys:List Key
  nodup:keys.Nodup
  exact:∀k,k∈keys↔k∈c.1

def actualOldComponentInheritedRoles432
    (Q:ActualOldOrderedComponentKeys432 D SLog mult Bset Kset O N M L cutN read c):
    List (ActualOldComponentInheritedRole432 D SLog mult):=
  Q.keys.filterMap (actualOldComponentInheritedRole432 D SLog mult Bset Kset O)

theorem actualOldComponentInheritedRoles_mem432
    (Q:ActualOldOrderedComponentKeys432 D SLog mult Bset Kset O N M L cutN read c)
    (r:ActualOldComponentInheritedRole432 D SLog mult):
    r∈actualOldComponentInheritedRoles432 D SLog mult Bset Kset O N M L cutN read c Q↔
      ∃k∈c.1,actualOldComponentInheritedRole432 D SLog mult Bset Kset O k=some r:=by
  unfold actualOldComponentInheritedRoles432
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨k,hk,hr⟩
    exact ⟨k,(Q.exact k).mp hk,hr⟩
  · rintro ⟨k,hk,hr⟩
    exact ⟨k,(Q.exact k).mpr hk,hr⟩

/-- Exact role lists for the old physical marked branch.
Keep the original complete order separately, since filtering
by role is not a signed exterior product. -/
def actualOldComponentOldECopies432
    (Q:ActualOldOrderedComponentKeys432 D SLog mult Bset Kset O N M L cutN read c):
    List (Σe:E,Fin (mult (.inl e))):=
  (actualOldComponentInheritedRoles432 D SLog mult Bset Kset O N M L cutN read c Q).filterMap
    fun r=>match r with | .inl e=>some e | _=>none

def actualOldComponentOptionalCopies432
    (Q:ActualOldOrderedComponentKeys432 D SLog mult Bset Kset O N M L cutN read c):
    List Optional:=
  (actualOldComponentInheritedRoles432 D SLog mult Bset Kset O N M L cutN read c Q).filterMap
    fun r=>match r with | .inr (.inl u)=>some u | _=>none

def actualOldComponentFinalKCopies432
    (Q:ActualOldOrderedComponentKeys432 D SLog mult Bset Kset O N M L cutN read c):
    List K:=
  (actualOldComponentInheritedRoles432 D SLog mult Bset Kset O N M L cutN read c Q).filterMap
    fun r=>match r with | .inr (.inr k)=>some k | _=>none

end
end Step17Source.Occupied.Marked
