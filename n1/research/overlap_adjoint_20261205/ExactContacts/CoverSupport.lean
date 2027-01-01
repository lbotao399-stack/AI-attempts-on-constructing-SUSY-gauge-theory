import ExactContacts.CoverSign
import ExactContacts.Axis

/-! # Directional support before identifying sheets -/

noncomputable section
open LatticeGap XuGap.ActualFiniteSU2OverlapU01
namespace ExactContacts.Cover

variable {n : ℕ} [NeZero n]

def diff (U : Config n) (μ : Fin 4) : Op n :=
  (1/2 : ℂ) • (Magnetic.coverShift U μ - star (Magnetic.coverShift U μ))

theorem edge {U : Config n} {μ : Fin 4} {i j : Slot n}
    (h : Magnetic.coverShift U μ i j ≠ 0) : j.1 = advance i.1 μ := by
  unfold Magnetic.coverShift at h
  split at h
  · next e => exact e.1
  contradiction

theorem neighbor {U : Config n} {μ : Fin 4} {i j : Slot n}
    (h : diff U μ i j ≠ 0) :
    j.1 = advance i.1 μ ∨ i.1 = advance j.1 μ := by
  by_cases e : Magnetic.coverShift U μ i j = 0
  · exact Or.inr (edge (U := U) (i := j) (j := i) fun w =>
      h (by simp [diff,Matrix.star_apply,e,w]))
  exact Or.inl (edge e)

theorem parity (he : Even n) {U : Config n} {d : List (Fin 4)} {i j : Slot n}
    (h : Magnetic.coverDiffs U d i j ≠ 0) (μ : Fin 4) :
    (coord j.1 μ).val % 2 = ((coord i.1 μ).val + d.count μ) % 2 := by
  induction d generalizing i with
  | nil =>
    by_cases e : i = j
    · simp [e]
    simp [Magnetic.coverDiffs,Matrix.one_apply,e] at h
  | cons ν d ih =>
    change (diff U ν * Magnetic.coverDiffs U d) i j ≠ 0 at h
    obtain ⟨k,a,b⟩ := through h
    rw [ih b]
    by_cases e : ν = μ
    · subst ν
      rw [List.count_cons_self]
      rcases neighbor a with t | t
      · rw [t]
        have u := step_mod_two he i.1 μ
        omega
      rw [t]
      have u := step_mod_two he k.1 μ
      omega
    rw [List.count_cons_of_ne e]
    rcases neighbor a with t | t <;> rw [t,coord_unchanged _ e]

theorem reach {U : Config (2*n)} {d : List (Fin 4)} {i j : Slot (2*n)}
    (h : Magnetic.coverDiffs U d i j ≠ 0) (μ : Fin 4) :
    near (coord i.1 μ) (coord j.1 μ) (d.count μ) := by
  induction d generalizing i with
  | nil =>
    by_cases e : i = j
    · simp [near,e]
    simp [Magnetic.coverDiffs,Matrix.one_apply,e] at h
  | cons ν d ih =>
    change (diff U ν * Magnetic.coverDiffs U d) i j ≠ 0 at h
    obtain ⟨k,a,b⟩ := through h
    by_cases e : ν = μ
    · subst ν
      rw [List.count_cons_self,Nat.add_comm]
      refine near_chain ?_ (ih b)
      rcases neighbor a with t | t
      · rw [t,coord_increment]; exact near_succ _
      rw [near_swap,t,coord_increment]; exact near_succ _
    rw [List.count_cons_of_ne e]
    have z := ih b
    rcases neighbor a with t | t
    · rwa [t,coord_unchanged _ e] at z
    rwa [t,coord_unchanged _ e]

end ExactContacts.Cover
