import Std

/-!
Scalar part of a complete polar-frame trace, after the sum of minors on
each allowed column selection has been evaluated as one. Each entry (a,b)
is an unselected/selected numerator for a mixed quartet. For t² = a/h,
1-t² = b/h, both recurrences clear the same product of denominators.
No division by a, by a vacuum, or by a kernel coefficient is used.
-/
namespace PolarTrace

abbrev Quartet := Nat × Nat

/-- Coefficient of m^r in m^s times the product of (a+b m²).
The guard rules out negative residual degree before natural subtraction. -/
def mass (s : Nat) : List Quartet → Nat → Nat
  | [], r => if r = s then 1 else 0
  | z :: zs, r => z.1 * mass s zs r +
      if 2 ≤ r then z.2 * mass s zs (r-2) else 0

/-- Complete word sum on two separately counted chiralities. Each selected
mixed line consumes one pair on each side. All compulsory kernel pairs must
be present when no mixed lines remain. -/
def word (σ τ : Nat) : List Quartet → Nat → Nat → Nat
  | [], k, q => if k = σ ∧ q = τ then 1 else 0
  | z :: zs, k, q => z.1 * word σ τ zs k q +
      if 1 ≤ k ∧ 1 ≤ q then z.2 * word σ τ zs (k-1) (q-1) else 0

theorem mass_below (s : Nat) (zs : List Quartet) (r : Nat) (h : r < s) :
    mass s zs r = 0 := by
  induction zs generalizing r with
  | nil => rw [mass, if_neg (by omega)]
  | cons z zs ih =>
    rw [mass, ih _ h, ih (r-2) (by omega)]
    simp

theorem mass_above (s : Nat) (zs : List Quartet) (r : Nat)
    (h : s + 2 * zs.length < r) : mass s zs r = 0 := by
  induction zs generalizing r with
  | nil => rw [mass, if_neg (by omega)]
  | cons z zs ih =>
    rw [List.length_cons] at h
    rw [mass, ih r (by omega), ih (r-2) (by omega)]
    simp

/-- (S1), written without truncated subtraction in the signed-index test. -/
theorem trace_eq (σ τ : Nat) (zs : List Quartet) (k q : Nat) :
    word σ τ zs k q =
      if k + τ = q + σ then mass (σ+τ) zs (k+q) else 0 := by
  induction zs generalizing k q with
  | nil =>
    rw [word, mass]
    by_cases h : k+τ = q+σ
    · rw [if_pos h]
      by_cases he : k+q = σ+τ
      · rw [if_pos he, if_pos (by omega)]
      · rw [if_neg he, if_neg (by omega)]
    · rw [if_neg h, if_neg (by omega)]
  | cons z zs ih =>
    rw [word, ih k q, ih (k-1) (q-1), mass]
    by_cases hp : 1 ≤ k ∧ 1 ≤ q
    · rw [if_pos hp, if_pos (show 2 ≤ k+q by omega),
        show k-1+(q-1) = k+q-2 by omega]
      by_cases he : k+τ = q+σ
      · have h' : k-1+τ = q-1+σ := by omega
        simp [he, h']
      · have h' : k-1+τ ≠ q-1+σ := by omega
        simp [he, h']
    · rw [if_neg hp]
      by_cases he : k+τ = q+σ
      · rw [if_pos he, if_pos he]
        by_cases hr : 2 ≤ k+q
        · rw [if_pos hr, mass_below (σ+τ) zs (k+q-2) (by omega)]; simp
        · rw [if_neg hr]
      · simp [he]

theorem trace_indicator (σ τ : Nat) (zs : List Quartet) (k q : Nat) :
    word σ τ zs k q =
      (if k+τ = q+σ then 1 else 0) * mass (σ+τ) zs (k+q) := by
  rw [trace_eq]
  by_cases h : k+τ = q+σ <;> simp [h]

/-- Every nonzero coefficient uses an attainable common number of mixed lines. -/
theorem word_support (σ τ : Nat) (zs : List Quartet) (k q : Nat)
    (h : word σ τ zs k q ≠ 0) :
    ∃ j ≤ zs.length, k = σ+j ∧ q = τ+j := by
  rw [trace_eq] at h
  by_cases he : k+τ = q+σ
  · rw [if_pos he] at h
    have hlo : ¬ k+q < σ+τ := fun hlt => h (mass_below _ _ _ hlt)
    have hhi : ¬ σ+τ + 2*zs.length < k+q := fun hlt => h (mass_above _ _ _ hlt)
    exact ⟨k-σ, by omega, by omega, by omega⟩
  · exact False.elim (h (if_neg he))

def leading : List Quartet → Nat
  | [] => 1
  | z :: zs => z.1 * leading zs

/-- One mixed line, summed without reciprocals. -/
def single : List Quartet → Nat
  | [] => 0
  | z :: zs => z.1 * single zs + z.2 * leading zs

theorem mass_leading (s : Nat) (zs : List Quartet) : mass s zs s = leading zs := by
  induction zs with
  | nil => simp [mass, leading]
  | cons z zs ih =>
    rw [mass, leading, ih]
    by_cases h : 2 ≤ s
    · rw [if_pos h, mass_below s zs (s-2) (by omega)]; simp
    · rw [if_neg h]; simp

theorem mass_single (s : Nat) (zs : List Quartet) : mass s zs (s+2) = single zs := by
  induction zs with
  | nil => simp [mass, single]
  | cons z zs ih =>
    rw [mass, single, ih, if_pos (by omega), Nat.add_sub_cancel, mass_leading]

/-- (P3) before integration. The only surviving kernel pattern is (0,q). -/
theorem zero_left (σ τ : Nat) (zs : List Quartet) (q : Nat) :
    word σ τ zs 0 q = if σ = 0 ∧ q = τ then leading zs else 0 := by
  induction zs with
  | nil => simp [word, leading, eq_comm (a := σ) (b := 0)]
  | cons z zs ih =>
    rw [word, leading, ih]
    by_cases h : σ = 0 ∧ q = τ <;> simp [h]

/-- One physical pair can fill one compulsory line or choose one mixed line. -/
theorem one_left (σ τ : Nat) (zs : List Quartet) (q : Nat) :
    word σ τ zs 1 q =
      if σ = 1 ∧ q = τ then leading zs else
      if σ = 0 ∧ q = τ+1 then single zs else 0 := by
  rw [trace_eq]
  by_cases he : 1+τ = q+σ
  · rw [if_pos he]
    by_cases h : σ = 1 ∧ q = τ
    · rw [if_pos h, show 1+q = σ+τ by omega, mass_leading]
    · rw [if_neg h]
      by_cases t : σ = 0 ∧ q = τ+1
      · rw [if_pos t, show 1+q = σ+τ+2 by omega, mass_single]
      · rw [if_neg t, mass_below _ _ _ (by omega)]
  · rw [if_neg he, if_neg (by omega), if_neg (by omega)]

end PolarTrace
