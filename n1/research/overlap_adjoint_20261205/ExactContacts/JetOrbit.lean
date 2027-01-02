import ExactContacts.Data

/-!
# Symmetric distribution of a sorted derivative list

Only distinct permutations are counted. Repeated directions have
their usual multiplicity in the derivatives. Changing the names of
the directions is a bijection on the lists in this finite sum.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry
namespace ExactContacts.Jet

abbrev Directions := List (Fin 4)

def sort (γ : Directions) := γ.insertionSort (· ≤ ·)

def orbit (γ : Directions) : Finset Directions := γ.permutations.toFinset

theorem member {γ δ : Directions} : γ ∈ orbit δ ↔ γ.Perm δ := by
  rw [orbit,List.mem_toFinset,List.mem_permutations]

theorem orbit_eq {γ δ : Directions} (a : γ.Perm δ) : orbit γ = orbit δ := by
  ext v
  rw [member,member]
  exact ⟨fun p => p.trans a,fun p => p.trans a.symm⟩

theorem orbit_pos (γ : Directions) : 0 < (orbit γ).card :=
  Finset.card_pos.mpr ⟨_,member.mpr (List.Perm.refl γ)⟩

theorem card_map (e : Equiv.Perm (Fin 4)) (γ : Directions) :
    (orbit (γ.map e)).card = (orbit γ).card := by
  refine Finset.card_bij' (fun δ _ => δ.map e.symm) (fun δ _ => δ.map e) ?_ ?_ ?_ ?_
  · intro δ h
    apply member.mpr
    simpa using (member.mp h).map e.symm
  · exact fun _ h => member.mpr ((member.mp h).map e)
  · intro δ _; simp
  · intro δ _; simp

theorem perm (γ : Directions) : (sort γ).Perm γ := List.perm_insertionSort _ _

theorem ordered (γ : Directions) : (sort γ).Sorted (· ≤ ·) := List.sorted_insertionSort _ _

theorem sort_eq {γ δ : Directions} (h : γ.Perm δ) : sort γ = sort δ :=
  List.Perm.eq_of_sorted (fun _ _ _ _ => le_antisymm) (ordered γ) (ordered δ)
    ((perm γ).trans (h.trans (perm δ).symm))

theorem sort_cons (x : Fin 4) (γ : Directions) :
    sort (x::γ) = List.orderedInsert (· ≤ ·) x (sort γ) := rfl

theorem sign_sort (i : Fin 4) (γ : Directions) : sign i (sort γ) = sign i γ := by
  rw [sign,sign,(perm γ).count_eq]

def share (γ : Directions) : ℂ := ((orbit γ).card : ℂ)⁻¹

theorem share_perm {γ δ : Directions} (h : γ.Perm δ) : share γ = share δ := by
  rw [share,share,orbit_eq h]

theorem total_share (γ : Directions) : (orbit γ).card • share γ = 1 := by
  have h := orbit_pos γ
  rw [share,nsmul_eq_mul,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr h.ne')]

end ExactContacts.Jet
