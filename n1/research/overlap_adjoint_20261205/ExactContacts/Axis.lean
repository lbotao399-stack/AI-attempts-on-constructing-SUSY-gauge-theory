import ExactContacts.Commutator

/-!
# Returns in a single coordinate

Odd displacement in any one direction prevents a contact, no matter
how many changes of direction occur elsewhere. A double step in a
direction absent from the rest of the path can be removed in place.
-/

noncomputable section
open scoped Matrix
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01

namespace ExactContacts
variable {n : ℕ} [NeZero n]

theorem step_cases {U : Config n} {μ : Fin 4} {i j : Slot n}
    (h : wilsonDiff U μ i j ≠ 0) :
    j.1 = advance i.1 μ ∨ i.1 = advance j.1 μ := by
  by_cases e : shift U μ i j = 0
  · right
    apply star_shift_support (U := U) (i := i) (j := j)
    exact fun q => h (by simp [wilsonDiff, e, q])
  exact Or.inl (shift_support e)

theorem coord_fixed {U : Config n} {ds : List (Fin 4)} {i j : Slot n}
    {μ : Fin 4} (ha : μ ∉ ds) (h : spinDiffs U ds i j ≠ 0) :
    coord i.1 μ = coord j.1 μ := by
  induction ds generalizing i with
  | nil =>
    by_cases q : i = j
    · rw [q]
    simp [spinDiffs, Matrix.one_apply, q] at h
  | cons ν ds ih =>
    change (wilsonDiff U ν * spinDiffs U ds) i j ≠ 0 at h
    obtain ⟨k, a, b⟩ := through h
    have d : ν ≠ μ := fun e => ha (by simp [e])
    rw [← ih (fun z => ha (List.mem_cons_of_mem ν z)) b]
    rcases step_cases a with s | s <;> rw [s, coord_unchanged _ d]

theorem step_mod_two (he : Even n) (x : Site n) (μ : Fin 4) :
    (coord (advance x μ) μ).val % 2 = ((coord x μ).val + 1) % 2 := by
  rw [coord_increment]
  obtain ⟨k, hk⟩ := he
  generalize coord x μ = i
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [Fin.val_add_one]
    split
    · next e => rw [e, Fin.val_last]; omega
    · rfl

theorem coord_parity (he : Even n) {U : Config n} {ds : List (Fin 4)} {i j : Slot n}
    (h : spinDiffs U ds i j ≠ 0) (μ : Fin 4) :
    (coord j.1 μ).val % 2 = ((coord i.1 μ).val + ds.count μ) % 2 := by
  induction ds generalizing i with
  | nil =>
    by_cases e : i = j
    · simp [e]
    simp [spinDiffs, Matrix.one_apply, e] at h
  | cons ν ds ih =>
    change (wilsonDiff U ν * spinDiffs U ds) i j ≠ 0 at h
    obtain ⟨k, a, b⟩ := through h
    rw [ih b]
    by_cases d : ν = μ
    · subst ν
      rw [List.count_cons_self]
      rcases step_cases a with s | s
      · rw [s]
        have e := step_mod_two he i.1 μ
        omega
      · rw [s]
        have e := step_mod_two he k.1 μ
        omega
    · rw [List.count_cons_of_ne d]
      rcases step_cases a with s | s <;> rw [s, coord_unchanged _ d]

theorem axis_odd (he : Even n) (U : Config n) (ds : List (Fin 4))
    (μ : Fin 4) (ho : Odd (ds.count μ)) {i j : Slot n} (e : i.1 = j.1) :
    spinDiffs U ds i j = 0 := by
  by_contra d
  have h := coord_parity he d μ
  rw [e] at h
  obtain ⟨k, hk⟩ := ho
  omega

theorem kernel_axis_odd (he : Even n) (U : Config n) (ds es : List (Fin 4))
    (μ : Fin 4) (ho : Odd (ds.count μ + es.count μ))
    (x : Site n) (α β : Fin 4) (i j : Fin 3) :
    kernel U ds es (x,α,i) (x,β,j) = 0 := by
  rw [kernel_entry, axis_odd he U (ds ++ es.reverse) μ (by simpa using ho)
    (i := (x,α,i)) (j := (x,α,j)) rfl, zero_mul, mul_zero]

private theorem forward_coord (hn : 4 ≤ n) (U : Config n) (μ : Fin 4)
    {i j : Slot n} (h : coord i.1 μ = coord j.1 μ) : (shift U μ * shift U μ) i j = 0 := by
  by_contra e
  obtain ⟨k, a, b⟩ := through e
  rw [shift_support b, shift_support a, coord_increment, coord_increment, add_assoc] at h
  have d : (1 : Fin n) + 1 = 0 := add_left_cancel (h.symm.trans (add_zero _).symm)
  have z := congrArg Fin.val d
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega),
      Nat.mod_eq_of_lt (show 1+1 < n by omega), Fin.val_zero] at z
  omega

theorem square_coord (hn : 4 ≤ n) (U : Config n) (μ : Fin 4) {i j : Slot n}
    (h : coord i.1 μ = coord j.1 μ) :
    (wilsonDiff U μ * wilsonDiff U μ) i j = -(1/2 : ℂ) * (1 : Op n) i j := by
  have e : (star (shift U μ) * star (shift U μ)) i j = 0 := by
    rw [← star_mul, Matrix.star_apply, forward_coord hn U μ h.symm, star_zero]
  simp only [wilsonDiff, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub,
    Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, forward_coord hn U μ h, e,
    actual_shift_unitaryL, actual_shift_unitaryR]
  ring

/-- Insert a scalar diagonal block between two paths avoiding that coordinate. -/
theorem insert_coord (U : Config n) (μ : Fin 4) {a b : List (Fin 4)} (ha : μ ∉ a) (hb : μ ∉ b)
    {T : Op n} {c : ℂ} (ht : ∀ i j : Slot n, coord i.1 μ = coord j.1 μ →
        T i j = c * (1 : Op n) i j)
    {i j : Slot n} (h : coord i.1 μ = coord j.1 μ) :
    (spinDiffs U a * T * spinDiffs U b) i j =
      c * spinDiffs U (a ++ b) i j := by
  have e : (spinDiffs U a * T * spinDiffs U b) i j =
      (spinDiffs U a * (c • (1 : Op n)) * spinDiffs U b) i j := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases p : spinDiffs U a i l = 0
    · simp [p]
    by_cases q : spinDiffs U b k j = 0
    · simp [q]
    rw [ht _ _ ((coord_fixed ha p).symm.trans (h.trans (coord_fixed hb q).symm)),
      Matrix.smul_apply, smul_eq_mul]
  rw [e, mul_smul_comm, mul_one, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul, spin_append]

theorem remove_double (hn : 4 ≤ n) (U : Config n) (μ : Fin 4) {a b : List (Fin 4)}
    (ha : μ ∉ a) (hb : μ ∉ b) {i j : Slot n} (h : i.1 = j.1) :
    spinDiffs U (a ++ μ :: μ :: b) i j = -(1/2 : ℂ) * spinDiffs U (a ++ b) i j := by
  rw [spin_append]
  change (spinDiffs U a * (wilsonDiff U μ * (wilsonDiff U μ * spinDiffs U b))) i j = _
  rw [← mul_assoc (wilsonDiff U μ), ← mul_assoc]
  exact insert_coord U μ ha hb (fun _ _ e => square_coord hn U μ e) (congrArg (fun x => coord x μ) h)

end ExactContacts
