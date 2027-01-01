import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The finite-support identity of overlap_anchor_flags_jan01.md §2.
Original marked regular support is enlarged only after its own guard
has been split; flags still belong to their original exceptional
owners. A connected component is represented here by its actual
finite recorded vertices and closure under overlap of enlarged
supports. No estimate on the physical measure is assumed or claimed. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
variable {X V:Type*}[DecidableEq X][DecidableEq V]

theorem actualPaperMarkedGuardSplit432 (D Xold Xnew:Finset X)
    (hsub:Xold⊆Xnew):
    (if Disjoint Xold D then (1:ℕ) else 0)=
      (if Disjoint Xnew D then 1 else 0)+
      (if Disjoint Xold D ∧ ¬Disjoint (Xnew\Xold) D then 1 else 0):=by
  classical
  have he:Disjoint Xnew D ↔ Disjoint Xold D ∧ Disjoint (Xnew\Xold) D:=by
    constructor
    · intro h
      exact ⟨h.mono_left hsub,h.mono_left (by intro x hx; exact (Finset.mem_sdiff.mp hx).1)⟩
    · rintro ⟨h0,h1⟩
      rw [Finset.disjoint_left] at h0 h1 ⊢
      intro x hx hd
      by_cases hx0:x∈Xold
      · exact h0 hx0 hd
      · exact h1 (Finset.mem_sdiff.mpr ⟨hx,hx0⟩) hd
  by_cases h0:Disjoint Xold D <;> by_cases h1:Disjoint (Xnew\Xold) D <;> simp [he,h0,h1]

theorem actualPaperFlagComponentAssigned432
    (D:Finset X)(all C:Finset V)(old enlarged assigned:V→Finset X)
    (hC:C⊆all)(hGrow:∀v∈all,old v⊆enlarged v)
    (hAssigned:∀v∈all,assigned v⊆old v ∧ assigned v⊆D)
    (hOwner:∀x∈D,∃v∈all,x∈assigned v)
    (hClosed:∀v∈C,∀w∈all,(enlarged v∩enlarged w).Nonempty→w∈C):
    (C.biUnion enlarged)∩D=C.biUnion assigned:=by
  classical
  ext x
  simp only [Finset.mem_inter,Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨v,hv,hxv⟩,hxD⟩
    obtain ⟨w,hw,hxa⟩:=hOwner x hxD
    have hxw:=hGrow w hw ((hAssigned w hw).1 hxa)
    exact ⟨w,hClosed v hv w hw ⟨x,Finset.mem_inter.mpr ⟨hxv,hxw⟩⟩,hxa⟩
  · rintro ⟨v,hv,hx⟩
    have h:=hAssigned v (hC hv)
    exact ⟨⟨v,hv,hGrow v (hC hv) (h.1 hx)⟩,h.2 hx⟩

theorem actualPaperMissingRegularHasSameComponentOwner432
    (D:Finset X)(all C:Finset V)(old enlarged assigned:V→Finset X)
    (hC:C⊆all)(hGrow:∀v∈all,old v⊆enlarged v)
    (hAssigned:∀v∈all,assigned v⊆old v ∧ assigned v⊆D)
    (hOwner:∀x∈D,∃v∈all,x∈assigned v)
    (hClosed:∀v∈C,∀w∈all,(enlarged v∩enlarged w).Nonempty→w∈C)
    (v:V)(hv:v∈C)(hMissing:¬Disjoint (enlarged v\old v) D):
    ∃w∈C,w≠v ∧ ∃x∈assigned w,x∈enlarged v ∧ x∉old v:=by
  classical
  rw [Finset.disjoint_left] at hMissing
  push_neg at hMissing
  obtain ⟨x,hx,hxD⟩:=hMissing
  obtain ⟨w,hw,hxw⟩:=hOwner x hxD
  have hh:=Finset.mem_sdiff.mp hx
  have hxwe:=hGrow w hw ((hAssigned w hw).1 hxw)
  refine ⟨w,hClosed v hv w hw ⟨x,Finset.mem_inter.mpr ⟨hh.1,hxwe⟩⟩,?_,x,hxw,hh.1,hh.2⟩
  intro he
  subst w
  exact hh.2 ((hAssigned v (hC hv)).1 hxw)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualPaperMarkedGuardSplit432
#print axioms Step17Source.Occupied.Marked.actualPaperFlagComponentAssigned432
#print axioms Step17Source.Occupied.Marked.actualPaperMissingRegularHasSameComponentOwner432
