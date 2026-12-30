import GroupedPaths.DirectedSlots
import Mathlib.Order.Filter.AtTopBot.Finset

/-! Restrict each actual path type to its own finite set. Every assignment survives eventually in this directed family. An accept is retained even when the path set is empty. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualGeneratedPathRow851 ActualRecordPathAssignments851 Filter
variable {n : ℕ} {O : Fin n → Type} {P : (i : Fin n) → Fin n → Type}

def embedSlot (u : ∀ i, Finset (O i)) (v : ∀ i j, Finset (P i j)) (i : Fin n) :
    SlotChoice (O := fun j => ↥(u j)) (P := fun j k => ↥(v j k)) i →
      SlotChoice (O := O) (P := P) i
  | .inl p => .inl p.val
  | .inr (.inl p) => .inr (.inl ⟨p.1, p.2.val⟩)
  | .inr (.inr z) => .inr (.inr z)

theorem embedSlot_injective (u : ∀ i, Finset (O i)) (v : ∀ i j, Finset (P i j))
    (i : Fin n) : Function.Injective (embedSlot u v i) := by
  intro x y
  rcases x with x | ⟨⟨j, x⟩ | x⟩ <;> rcases y with y | ⟨⟨k, y⟩ | y⟩ <;>
    simp [embedSlot, Sigma.mk.injEq]
  rintro rfl h
  exact ⟨rfl, heq_of_eq (Subtype.ext (eq_of_heq h))⟩

def embedRoster (u : ∀ i, Finset (O i)) (v : ∀ i j, Finset (P i j)) :
    (∀ i, SlotChoice (O := fun j => ↥(u j)) (P := fun j k => ↥(v j k)) i) ↪
      (∀ i, SlotChoice (O := O) (P := P) i) where
  toFun d i := embedSlot u v i (d i)
  inj' _ _ e := funext (fun i => embedSlot_injective u v i (congrFun e i))

def finiteRoster (u : ∀ i, Finset (O i)) (v : ∀ i j, Finset (P i j)) :=
  Finset.univ.map (embedRoster u v)

def openIndex (i : Fin n) (p : O i) : Σ i, SlotChoice (O := O) (P := P) i :=
  ⟨i, .inl p⟩

def pairIndex (i j : Fin n) (p : P i j) : Σ i, SlotChoice (O := O) (P := P) i :=
  ⟨i, .inr (.inl ⟨j, p⟩)⟩

theorem openIndex_injective (i : Fin n) : Function.Injective (openIndex (O := O) (P := P) i) := by
  intro x y h
  simpa [openIndex] using h

theorem pairIndex_injective (i j : Fin n) :
    Function.Injective (pairIndex (O := O) (P := P) i j) := by
  intro x y h
  simpa [pairIndex] using h

def openCut (u : Finset (Σ i, SlotChoice (O := O) (P := P) i)) (i : Fin n) :=
  u.preimage (openIndex i) (openIndex_injective i).injOn

def pairCut (u : Finset (Σ i, SlotChoice (O := O) (P := P) i)) (i j : Fin n) :=
  u.preimage (pairIndex i j) (pairIndex_injective i j).injOn

theorem roster_exhausts :
    Tendsto (fun u : Finset (Σ i, SlotChoice (O := O) (P := P) i) =>
      finiteRoster (openCut u) (pairCut u)) atTop atTop := by
  classical
  apply tendsto_atTop.2
  intro s
  let u := s.biUnion (fun d => Finset.univ.image
    (fun i => (⟨i, d i⟩ : Σ j, SlotChoice (O := O) (P := P) j)))
  filter_upwards [eventually_ge_atTop u] with t ht
  intro d hd
  have hit (i : Fin n) : (⟨i, d i⟩ : Σ j, SlotChoice (O := O) (P := P) j) ∈ t :=
    ht (Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
  have hl (i : Fin n) : ∃ y, embedSlot (openCut t) (pairCut t) i y = d i := by
    have h := hit i
    cases e : d i with
    | inl p =>
      rw [e] at h
      exact ⟨.inl ⟨p, Finset.mem_preimage.mpr h⟩, rfl⟩
    | inr z =>
      rw [e] at h
      rcases z with ⟨j, p⟩ | z
      · exact ⟨.inr (.inl ⟨j, p, Finset.mem_preimage.mpr h⟩), rfl⟩
      · exact ⟨.inr (.inr z), rfl⟩
  choose y hy using hl
  exact Finset.mem_map.mpr ⟨y, Finset.mem_univ _, funext hy⟩

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.embedSlot
#print axioms XuGap.GroupedPaths.embedSlot_injective
#print axioms XuGap.GroupedPaths.embedRoster
#print axioms XuGap.GroupedPaths.finiteRoster
#print axioms XuGap.GroupedPaths.openIndex
#print axioms XuGap.GroupedPaths.pairIndex
#print axioms XuGap.GroupedPaths.openIndex_injective
#print axioms XuGap.GroupedPaths.pairIndex_injective
#print axioms XuGap.GroupedPaths.openCut
#print axioms XuGap.GroupedPaths.pairCut
#print axioms XuGap.GroupedPaths.roster_exhausts
