import LatticeGap.Fields

/-!
# The support of the microscopic centred differences

All assertions are pointwise in the original link field.  No smoothness, mass,
spectral or invertibility assumption is used.  In particular the seam is kept.
-/

noncomputable section
open scoped Matrix
open LatticeGap XuGap.ActualFiniteSU2OverlapU01

namespace ExactContacts

variable {n : ℕ} [NeZero n]

/-- The two vertex classes of an even torus. -/
def chess (x : Site n) : ℕ :=
  (x.1.val + x.2.1.val + x.2.2.1.val + x.2.2.2.val) % 2

private theorem val_step (he : Even n) (i : Fin n) :
    (i + 1).val % 2 = (i.val + 1) % 2 := by
  obtain ⟨k, hk⟩ := he
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [Fin.val_add_one]
    split
    · next h => rw [h, Fin.val_last]; omega
    · rfl

theorem chess_step (he : Even n) (x : Site n) (μ : Fin 4) :
    chess (advance x μ) = (chess x + 1) % 2 := by
  have a := val_step he x.1
  have b := val_step he x.2.1
  have c := val_step he x.2.2.1
  have d := val_step he x.2.2.2
  fin_cases μ <;> simp [chess, advance] <;> omega

theorem shift_support {U : Config n} {μ : Fin 4} {i j : Slot n}
    (h : shift U μ i j ≠ 0) : j.1 = advance i.1 μ := by
  unfold shift at h
  split at h
  · next e => exact e.1
  · contradiction

theorem star_shift_support {U : Config n} {μ : Fin 4} {i j : Slot n}
    (h : star (shift U μ) i j ≠ 0) : i.1 = advance j.1 μ := by
  apply shift_support (U := U)
  intro e
  simp [Matrix.star_apply, e] at h

theorem diff_support (he : Even n) {U : Config n} {μ : Fin 4} {i j : Slot n}
    (h : wilsonDiff U μ i j ≠ 0) : chess j.1 = (chess i.1 + 1) % 2 := by
  by_cases a : shift U μ i j = 0
  · have b : star (shift U μ) i j ≠ 0 := by
      intro e
      simp [wilsonDiff, a, e] at h
    rw [star_shift_support b, chess_step he]
    unfold chess
    omega
  · rw [shift_support a, chess_step he]

omit [NeZero n] in
/-- A nonzero matrix product has a nonzero summand, without any
assumption excluding cancellations between different paths. -/
theorem through {A B : Op n} {i j : Slot n} (h : (A * B) i j ≠ 0) :
    ∃ k, A i k ≠ 0 ∧ B k j ≠ 0 := by
  by_contra! hh
  apply h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases e : A i k = 0
  · rw [e, zero_mul]
  · rw [hh k e, mul_zero]

theorem spin_support (he : Even n) {U : Config n} {ds : List (Fin 4)} {i j : Slot n}
    (h : spinDiffs U ds i j ≠ 0) : chess j.1 = (chess i.1 + ds.length) % 2 := by
  induction ds generalizing i with
  | nil =>
    have e : i = j := by
      by_contra a
      simp [spinDiffs, Matrix.one_apply, a] at h
    subst i
    simp [chess]
  | cons μ ds ih =>
    change (wilsonDiff U μ * spinDiffs U ds) i j ≠ 0 at h
    obtain ⟨k, a, b⟩ := through h
    rw [ih b, diff_support he a, List.length_cons]
    omega

/-- The microscopic equal-site contraction, in lattice units. Its last
matrix is an ordinary transpose since the two rows are paired bilinearly. -/
def kernel (U : Config n) (ds es : List (Fin 4)) : Op n :=
  spinDiffs U ds * charge * (spinDiffs U es)ᵀ

theorem kernel_odd (he : Even n) (U : Config n) (ds es : List (Fin 4))
    (ho : Odd (ds.length + es.length)) {i j : Slot n} (hij : i.1 = j.1) :
    kernel U ds es i j = 0 := by
  by_contra hh
  obtain ⟨k, a, b⟩ := through hh
  obtain ⟨l, c, d⟩ := through a
  have e : l.1 = k.1 := by
    by_contra h
    simp [charge, liftSpin, h] at d
  have u := spin_support he c
  have v := spin_support he (show spinDiffs U es j k ≠ 0 from b)
  rw [e, hij] at u
  obtain ⟨m, hm⟩ := ho
  omega

theorem coord_increment (x : Site n) (μ : Fin 4) :
    coord (advance x μ) μ = coord x μ + 1 := by
  fin_cases μ <;> simp [coord, advance]

private theorem period_not_one (hn : 4 ≤ n) : (1 : Fin n) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega), Fin.val_zero] at this
  omega

private theorem period_not_two (hn : 4 ≤ n) : (1 : Fin n) + 1 ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega),
      Nat.mod_eq_of_lt (show 1+1 < n by omega), Fin.val_zero] at this
  omega

theorem coord_unchanged (x : Site n) {μ ν : Fin 4} (h : μ ≠ ν) :
    coord (advance x μ) ν = coord x ν := by
  fin_cases μ <;> fin_cases ν <;> simp_all [coord, advance]

theorem advance_inj_dir (hn : 4 ≤ n) (x : Site n) {μ ν : Fin 4}
    (e : advance x μ = advance x ν) : μ = ν := by
  by_contra h
  have a := congrArg (fun y => coord y μ) e
  dsimp at a
  rw [coord_increment, coord_unchanged _ (Ne.symm h)] at a
  exact period_not_one hn (add_left_cancel (a.trans (add_zero _).symm))

theorem two_forward (hn : 4 ≤ n) (x : Site n) (μ ν : Fin 4) :
    advance (advance x μ) ν ≠ x := by
  intro e
  have a := congrArg (fun y => coord y μ) e
  dsimp at a
  by_cases h : ν = μ
  · subst ν
    rw [coord_increment, coord_increment, add_assoc] at a
    exact period_not_two hn (add_left_cancel (a.trans (add_zero _).symm))
  · rw [coord_unchanged _ h, coord_increment] at a
    exact period_not_one hn (add_left_cancel (a.trans (add_zero _).symm))

end ExactContacts
