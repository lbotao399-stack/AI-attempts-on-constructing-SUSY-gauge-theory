import Mathlib.Data.List.Sort
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fin.Tuple.Basic

/-! Finite literal original role occurrence indexing and projection.
Every original first-basis/mark ordinal stays once, even empty
sets. Exact ordering of projected local list, not merely same set.
Source candidate for direct compiler's actual master ordinals. -/
namespace U07ActualAssignedOrdinal
open List
noncomputable section
variable {K P:Type}[DecidableEq K]
variable (n:ℕ)(owner:Fin n→K)(keys:List K)

def gatheredOrdinals:List (Fin n):=
  keys.flatMap fun k=>(List.finRange n).filter (fun i=>decide (owner i=k))
def selectedOrdinals:List (Fin n):=
  (List.finRange n).filter (fun i=>decide (owner i∈keys))

theorem gatheredOrdinalMem(i:Fin n):
    i∈gatheredOrdinals n owner keys↔i∈selectedOrdinals n owner keys:=by
  simp [gatheredOrdinals,selectedOrdinals,List.mem_flatMap,List.mem_filter]

theorem gatheredOrdinalNodup(hN:keys.Nodup): (gatheredOrdinals n owner keys).Nodup:=by
  unfold gatheredOrdinals
  apply List.nodup_flatMap.mpr
  refine ⟨fun k _=>List.Nodup.filter _ (List.nodup_finRange _),?_⟩
  apply hN.imp
  intro k k' hkk i hi hi'
  have h1:owner i=k:=of_decide_eq_true (List.mem_filter.mp hi).2
  have h2:owner i=k':=of_decide_eq_true (List.mem_filter.mp hi').2
  exact hkk (h1.symm.trans h2)

theorem gatheredOrdinalPerm(hN:keys.Nodup):
    (gatheredOrdinals n owner keys).Perm (selectedOrdinals n owner keys):=by
  classical
  apply List.perm_iff_count.mpr
  intro i
  rw [(gatheredOrdinalNodup n owner keys hN).count,
    (show (selectedOrdinals n owner keys).Nodup from
      List.Nodup.filter _ (List.nodup_finRange _)).count]
  simp [gatheredOrdinalMem n owner keys i]

theorem gatheredOrdinalOrdered(hN:keys.Nodup):
    (gatheredOrdinals n owner keys).mergeSort (fun a b=>decide (a≤b))=
      selectedOrdinals n owner keys:=by
  have hP:((gatheredOrdinals n owner keys).mergeSort (fun a b=>decide (a≤b))).Perm
      (selectedOrdinals n owner keys):=
    (List.mergeSort_perm _ _).trans (gatheredOrdinalPerm n owner keys hN)
  refine List.Perm.eq_of_pairwise' (r:=fun a b:Fin n=>a≤b) ?_ ?_ hP
  · exact List.pairwise_mergeSort' _ _
  · unfold selectedOrdinals
    have hS:(List.finRange n).Pairwise (· < ·):=by
      rw [List.finRange]
      exact List.pairwise_ofFn.mpr (fun {_ _} h=>h)
    exact (hS.imp (fun h=>le_of_lt h)).filter _

/-- Same exact numbered payload on the sorted local ordinal list. -/
theorem gatheredFirstOrdered (record:Fin n→ℕ×P)
    (hidx:∀i,(record i).1=i.val)(hN:keys.Nodup):
    ((keys.flatMap fun k=>((List.finRange n).filter
      (fun i=>decide (owner i=k))).map record).mergeSort
        (fun x y=>decide (x.1≤y.1)))=
      (selectedOrdinals n owner keys).map record:=by
  have hmap:(keys.flatMap fun k=>((List.finRange n).filter
      (fun i=>decide (owner i=k))).map record)=
      (gatheredOrdinals n owner keys).map record:=by
    simp [gatheredOrdinals,List.map_flatMap]
  rw [hmap,←List.map_mergeSort (r:=fun i j:Fin n=>decide (i≤j))
    (s:=fun x y:ℕ×P=>decide (x.1≤y.1)) (fun a _ b _=>by simp [hidx])]
  rw [gatheredOrdinalOrdered n owner keys hN]

/- A true partial role decoder commutes with filtering by its
original key when each present role carries the unique key through
the induced role predicate. This is literal list order. -/
omit [DecidableEq K] in
theorem filterMapPhysicalSelected {R:Type}(f:K→Option R)
    (p:K→Bool)(q:R→Bool)
    (h:∀k r,f k=some r→p k=q r)(ks:List K):
    (ks.filter p).filterMap f=(ks.filterMap f).filter q:=by
  induction ks with
  | nil=>rfl
  | cons k ks ih=>
    cases he:f k with
    | none=>cases hp:p k <;> simp [hp,he,ih]
    | some r=>
      have hr:=h k r he
      cases hq:q r <;> simp [hr,hq,he,ih]
end
end U07ActualAssignedOrdinal
#print axioms U07ActualAssignedOrdinal.gatheredOrdinalMem
#print axioms U07ActualAssignedOrdinal.gatheredOrdinalNodup
#print axioms U07ActualAssignedOrdinal.gatheredOrdinalPerm
#print axioms U07ActualAssignedOrdinal.gatheredOrdinalOrdered
#print axioms U07ActualAssignedOrdinal.gatheredFirstOrdered
#print axioms U07ActualAssignedOrdinal.filterMapPhysicalSelected
