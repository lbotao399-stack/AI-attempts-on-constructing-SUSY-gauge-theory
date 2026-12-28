import XuGap.CoordinateNorm

/-!
# Identification of the finite coefficient space with all subsets

The canonical listing follows the paired alphabet from U01.
Each subset contributes exactly once, in particular at top degree.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n : ℕ}

def listedSlots (s : Finset (Slot n)) :=
  (physicalAlphabet n).filter (fun i => decide (i ∈ s))

theorem listedSlots_toFinset (s : Finset (Slot n)) : (listedSlots s).toFinset = s := by
  ext i
  simp [listedSlots,physicalAlphabet_mem]

theorem listedSlots_unique {l : List (Slot n)} (hl : l.Sublist (physicalAlphabet n)) :
    listedSlots l.toFinset = l := by
  have he : l.filter (fun i => decide (i ∈ l.toFinset)) = l := by
    exact List.filter_eq_self.mpr fun a ha => by simp [ha]
  have hf : l.Sublist (listedSlots l.toFinset) := by
    have h := hl.filter (fun i => decide (i ∈ l.toFinset))
    rw [he] at h
    exact h
  have hn : (listedSlots l.toFinset).Nodup := (physicalAlphabet_nodup n).filter _
  apply Eq.symm
  apply hf.eq_of_length
  rw [← List.toFinset_card_of_nodup hn,listedSlots_toFinset,
    List.toFinset_card_of_nodup (hl.nodup (physicalAlphabet_nodup n))]

theorem sum_occupation_basis (f : List (Slot n) → ℝ) :
    ((physicalAlphabet n).sublists'.map f).sum =
    ∑ s : Finset (Slot n), f (listedSlots s) := by
  rw [← List.sum_toFinset f (List.nodup_sublists'.mpr (physicalAlphabet_nodup n))]
  refine Finset.sum_bij (fun l _ => l.toFinset) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a ha b hb h
    have ea := listedSlots_unique (List.mem_sublists'.mp (List.mem_toFinset.mp ha))
    have eb := listedSlots_unique (List.mem_sublists'.mp (List.mem_toFinset.mp hb))
    exact ea.symm.trans ((congrArg listedSlots h).trans eb)
  · intro s _
    exact ⟨listedSlots s,List.mem_toFinset.mpr (List.mem_sublists'.mpr List.filter_sublist),
      listedSlots_toFinset s⟩
  intro a ha
  rw [listedSlots_unique (List.mem_sublists'.mp (List.mem_toFinset.mp ha))]

def basisAmplitude (D : Op n) (s : Finset (Slot n)) := occupationKet D (listedSlots s)

theorem actualU1_basis_norm {r : ActualU1FiniteRegulator} {U : r.gaugeConfig}
    (hu : originalActive r U) :
    ∑ s : Finset r.slots, ‖basisAmplitude (r.actualD U) s‖^2 = 1 := by
  have h := actualU1_coefficient_norm hu
  rw [sum_occupation_basis] at h
  simpa only [basisAmplitude,Complex.normSq_eq_norm_sq] using h

end XuGap

#print axioms XuGap.listedSlots_toFinset
#print axioms XuGap.listedSlots_unique
#print axioms XuGap.sum_occupation_basis
#print axioms XuGap.actualU1_basis_norm
