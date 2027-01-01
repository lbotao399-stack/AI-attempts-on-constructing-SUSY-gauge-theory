import ExactContacts.Crossed

/-!
# The four orientations of a plaquette

Opposite steps do not have the same endpoint on a torus of side at
least four. This is essential for taking the norm square before summing
over color. The argument is valid also at the antiperiodic seam.
-/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01
namespace ExactContacts

variable {n : ℕ} [NeZero n]

def directed (U : Config n) (μ : Fin 4) (s : Bool) : Op n :=
  if s then shift U μ else star (shift U μ)

/-- Two oriented two-step paths, subtracted at the same starting slot. -/
def corner (U : Config n) (μ ν : Fin 4) (s t : Bool) : Op n :=
  directed U μ s * directed U ν t - directed U ν t * directed U μ s

def moved (s : Bool) (a b : Fin n) : Prop :=
  if s then b = a + 1 else a = b + 1

theorem direction_entry {U : Config n} {μ : Fin 4} {s : Bool} {i j : Slot n}
    (h : directed U μ s i j ≠ 0) :
    moved s (coord i.1 μ) (coord j.1 μ) ∧ ∀ ν, μ ≠ ν → coord i.1 ν = coord j.1 ν := by
  cases s with
  | false =>
    change star (shift U μ) i j ≠ 0 at h
    rw [star_shift_support h, coord_increment]
    exact ⟨rfl, fun _ e => coord_unchanged _ e⟩
  | true =>
    change shift U μ i j ≠ 0 at h
    rw [shift_support h, coord_increment]
    exact ⟨rfl, fun _ e => (coord_unchanged _ e).symm⟩

theorem corner_entry {U : Config n} {μ ν : Fin 4} (d : μ ≠ ν) {s t : Bool} {i j : Slot n}
    (h : corner U μ ν s t i j ≠ 0) :
    moved s (coord i.1 μ) (coord j.1 μ) ∧ moved t (coord i.1 ν) (coord j.1 ν) := by
  by_cases e : (directed U μ s * directed U ν t) i j = 0
  · have r : (directed U ν t * directed U μ s) i j ≠ 0 := by
      intro f; exact h (by simp [corner, e, f])
    obtain ⟨k, a, b⟩ := through r
    rw [(direction_entry a).2 _ d.symm, ← (direction_entry b).2 _ d]
    exact ⟨(direction_entry b).1, (direction_entry a).1⟩
  · obtain ⟨k, a, b⟩ := through e
    rw [← (direction_entry b).2 _ d.symm, (direction_entry a).2 _ d]
    exact ⟨(direction_entry a).1, (direction_entry b).1⟩

theorem distinct_steps (hn : 4 ≤ n) {a b : Fin n}
    (p : moved true a b) (q : moved false a b) : False := by
  change b = a + 1 at p
  change a = b + 1 at q
  rw [p, add_assoc] at q
  have e : (1 : Fin n) + 1 = 0 := add_left_cancel (q.symm.trans (add_zero _).symm)
  have z := congrArg Fin.val e
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega),
    Nat.mod_eq_of_lt (show 1+1 < n by omega), Fin.val_zero] at z
  omega

omit [NeZero n] in
theorem row_orthogonal {A B : Op n} {i : Slot n}
    (h : ∀ j, A i j ≠ 0 → B i j = 0) :
    ((A - B) * star (A - B)) i i = (A * star A) i i + (B * star B) i i := by
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.sub_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : A i j = 0
  · simp [e]
  · simp [h j e]

def oriented (U : Config n) (μ ν : Fin 4) (s : Bool) : Op n :=
  corner U μ ν s true - corner U μ ν s false

theorem oriented_split (hn : 4 ≤ n) (U : Config n) {μ ν : Fin 4} (d : μ ≠ ν)
    (s : Bool) (i : Slot n) :
    (oriented U μ ν s * star (oriented U μ ν s)) i i =
      (corner U μ ν s true * star (corner U μ ν s true)) i i +
      (corner U μ ν s false * star (corner U μ ν s false)) i i := by
  refine row_orthogonal ?_
  intro j a
  by_contra b
  exact distinct_steps hn (corner_entry d a).2 (corner_entry d b).2

theorem oriented_entry {U : Config n} {μ ν : Fin 4} (d : μ ≠ ν) {s : Bool} {i j : Slot n}
    (h : oriented U μ ν s i j ≠ 0) : moved s (coord i.1 μ) (coord j.1 μ) := by
  by_cases e : corner U μ ν s true i j = 0
  · have k : corner U μ ν s false i j ≠ 0 := by
      intro f; exact h (by simp [oriented, e, f])
    exact (corner_entry d k).1
  exact (corner_entry d e).1

theorem curl_oriented (U : Config n) (μ ν : Fin 4) :
    curl U μ ν = (1/4 : ℂ) • (oriented U μ ν true - oriented U μ ν false) := by
  simp only [curl, wilsonDiff, smul_mul_assoc, mul_smul_comm, smul_smul,
    show (1/2 : ℂ) * (1/2) = 1/4 by norm_num, ← smul_sub]
  congr 1
  simp only [oriented, corner, directed, ↓reduceIte, Bool.false_eq_true, mul_sub, sub_mul]
  abel

theorem loss_oriented (hn : 4 ≤ n) (U : Config n) {μ ν : Fin 4} (d : μ ≠ ν)
    (i : Slot n) :
    (32 : ℂ) * loss U μ ν i =
      (corner U μ ν true true * star (corner U μ ν true true)) i i +
      (corner U μ ν true false * star (corner U μ ν true false)) i i +
      ((corner U μ ν false true * star (corner U μ ν false true)) i i +
       (corner U μ ν false false * star (corner U μ ν false false)) i i) := by
  have h := loss_gram U μ ν i
  have q : ∀ j, oriented U μ ν true i j ≠ 0 → oriented U μ ν false i j = 0 := by
    intro j a
    by_contra b
    exact distinct_steps hn (oriented_entry d a) (oriented_entry d b)
  rw [curl_oriented, star_smul, show star (1/4 : ℂ) = 1/4 by simp,
    smul_mul_assoc, mul_smul_comm, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul, row_orthogonal q, oriented_split hn U d, oriented_split hn U d] at h
  linear_combination (norm := ring) -16 * h

end ExactContacts
