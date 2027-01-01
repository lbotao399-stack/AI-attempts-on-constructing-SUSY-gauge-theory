import IndexFour.Statements

/-!
# The pair: definitions and the closed nodes of `PairExists`

`pull` carries a pair section through all splits by linear interpolation. `Patch` is a subcomplex; the same edge recursion is used for the whole lattice
and for one closed unit cube. The five nodes `EdgeDecay`, `LengthKept`, `Weights`, `CubeData`, `Count` are closed statements; no lattice estimate is assumed.
-/

namespace IndexFour
noncomputable section
open scoped Matrix Kronecker BigOperators Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1BlockShiftU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01 IndexTransport

/-! ## The length of a pair -/

def flat (s : Pair) : EuclideanSpace ℂ (Fin 2 × Fin 2) := (WithLp.equiv 2 _).symm fun p => s p.1 p.2

/-- The Hilbert-Schmidt length. -/
def len (s : Pair) : ℝ := Real.sqrt (sq s)

theorem len_flat (s : Pair) : len s = ‖flat s‖ := by
  rw [EuclideanSpace.norm_eq, len, sq, Fintype.sum_prod_type]; rfl

theorem sq_nonneg' (s : Pair) : 0 ≤ sq s := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
theorem len_nonneg (s : Pair) : 0 ≤ len s := Real.sqrt_nonneg _
theorem len_sq (s : Pair) : len s ^ 2 = sq s := Real.sq_sqrt (sq_nonneg' s)
theorem flat_add (s t : Pair) : flat (s + t) = flat s + flat t := by ext p; rfl
theorem flat_sub (s t : Pair) : flat (s - t) = flat s - flat t := by ext p; rfl
theorem flat_smul (c : ℂ) (s : Pair) : flat (c • s) = c • flat s := by ext p; rfl

theorem len_add (s t : Pair) : len (s + t) ≤ len s + len t := by
  rw [len_flat, len_flat, len_flat, flat_add]; exact norm_add_le _ _
theorem len_sub_comm (s t : Pair) : len (s - t) = len (t - s) := by
  rw [len_flat, len_flat, flat_sub, flat_sub]; exact norm_sub_rev _ _
theorem len_smul (c : ℂ) (s : Pair) : len (c • s) = ‖c‖ * len s := by
  rw [len_flat, len_flat, flat_smul]; exact norm_smul _ _
theorem len_zero : len 0 = 0 := by rw [len_flat]; exact (congrArg norm (by ext p; rfl)).trans norm_zero
theorem len_sum {I : Type} (A : Finset I) (f : I → Pair) : len (∑ i ∈ A, f i) ≤ ∑ i ∈ A, len (f i) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [len_zero]
  | insert i A h ih => rw [Finset.sum_insert h, Finset.sum_insert h]; exact (len_add _ _).trans (by linarith)

theorem sq_trace (s : Pair) : ((sq s : ℝ) : ℂ) = (sᴴ * s).trace := by
  simp only [sq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_pow]
  have h (z : ℂ) : ((‖z‖ : ℝ) : ℂ) ^ 2 = star z * z := by rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  simp only [h]; ring

/-- Multiplication by a unitary matrix on the left keeps the length. -/
theorem len_unitary (u : Matrix (Fin 2) (Fin 2) ℂ) (h : uᴴ * u = 1) (s : Pair) : len (u * s) = len s := by
  have : sq (u * s) = sq s := by
    have a : ((sq (u * s) : ℝ) : ℂ) = ((sq s : ℝ) : ℂ) := by
      rw [sq_trace, sq_trace, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc uᴴ, h, Matrix.one_mul]
    exact_mod_cast a
  rw [len, this, len]

theorem len_link {X : Type} [Fintype X] [DecidableEq X] (U : Links X) (x : X) (μ : Fin 4) (s : Pair) : len ((fund U x μ).1 * s) = len s :=
  len_unitary _ (Matrix.mem_unitaryGroup_iff'.mp (fund U x μ).2) s

/-- The operator norm bounds left multiplication. -/
theorem len_mul (A : Matrix (Fin 2) (Fin 2) ℂ) (s : Pair) : len (A * s) ≤ ‖A‖ * len s := by
  have c (i : Fin 2) : ∑ a, ‖(A * s) a i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ a, ‖s a i‖ ^ 2 := by
    have := Matrix.l2_opNorm_mulVec A ((WithLp.equiv 2 _).symm fun a => s a i)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at this
    have q := pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at q
    exact q
  have t : sq (A * s) ≤ ‖A‖ ^ 2 * sq s := by
    simp only [sq]; rw [Finset.sum_comm, Finset.sum_comm (f := fun a i => ‖s a i‖ ^ 2), Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => c i
  calc len (A * s) ≤ Real.sqrt (‖A‖ ^ 2 * sq s) := Real.sqrt_le_sqrt t
    _ = ‖A‖ * len s := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), len]

/-! ## Interpolation through the splits -/

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The section after one split: on the edge from `x` to `x+μ` the weighted mean of `s x` and the value at the end, carried back to `x`. -/
def stretch (S : Sites X) (μ : Fin 4) (U : Links X) (s : X → Pair) (p : X × Fin 3) : Pair :=
  (((1 - (p.2 : ℝ) / 3 : ℝ)) : ℂ) • s p.1 + ((((p.2 : ℝ) / 3 : ℝ)) : ℂ) • ((fund U p.1 μ).1 * s (S.step μ p.1))

/-- The section after `m` splits. -/
def pull (S : Sites X) (link : ∀ m, Links (Level X m)) (s : X → Pair) : (m : ℕ) → Level X m → Pair
  | 0 => s
  | m + 1 => stretch (S.level m) (dir m) (link m) (pull S link s m)

/-- The value at `y` depends on the datum at `x` through this matrix. -/
def weight (S : Sites X) (link : ∀ m, Links (Level X m)) (m : ℕ) (y : Level X m) (x : X) : Pair :=
  pull S link (fun z => if z = x then 1 else 0) m y

/-- The site of the start lattice below a refined site. -/
def base : (m : ℕ) → Level X m → X
  | 0 => id
  | m + 1 => fun p => base m p.1

/-! ## Patches -/

/-- A subcomplex: vertices, and edges `x → x+ν`, such that two edges at one corner span a square whose opposite edges are in it. -/
structure Patch (S : Sites X) where
  vert : X → Prop
  edge : Fin 4 → X → Prop
  left : ∀ {ν x}, edge ν x → vert x
  right : ∀ {ν x}, edge ν x → vert (S.step ν x)
  square : ∀ {ν κ x}, ν ≠ κ → edge ν x → edge κ x → edge κ (S.step ν x)

/-- The whole lattice. -/
def Patch.whole (S : Sites X) : Patch S := ⟨fun _ => True, fun _ _ => True, fun _ => True.intro, fun _ => True.intro, fun _ _ _ => True.intro⟩

omit [Fintype X] [DecidableEq X] in
theorem split_same (S : Sites X) (μ : Fin 4) (p : X × Fin 3) : (S.split μ).step μ p = forward S μ p := by simp [Sites.split]
omit [Fintype X] [DecidableEq X] in
theorem split_other (S : Sites X) {μ ν : Fin 4} (h : ν ≠ μ) (p : X × Fin 3) : (S.split μ).step ν p = (S.step ν p.1, p.2) := by
  simp [Sites.split, h, Equiv.prodCongr_apply, Prod.map]

def Patch.split {S : Sites X} (P : Patch S) (μ : Fin 4) : Patch (S.split μ) where
  vert p := P.vert p.1 ∧ (p.2 = 0 ∨ P.edge μ p.1)
  edge ν p := if ν = μ then P.edge μ p.1 else P.edge ν p.1 ∧ (p.2 = 0 ∨ P.edge μ p.1)
  left := by
    intro ν p h
    by_cases e : ν = μ
    · rw [if_pos e] at h; exact ⟨P.left h, Or.inr h⟩
    · rw [if_neg e] at h; exact ⟨P.left h.1, h.2⟩
  right := by
    intro ν p h
    by_cases e : ν = μ
    · subst e; rw [if_pos rfl] at h; rw [split_same, forward]; split_ifs
      · exact ⟨P.right h, Or.inl rfl⟩
      · exact ⟨P.left h, Or.inr h⟩
    · rw [if_neg e] at h; rw [split_other S e]
      exact ⟨P.right h.1, h.2.imp id fun q => P.square e h.1 q⟩
  square := by
    intro ν κ p ne a b
    by_cases e : ν = μ
    · subst e; rw [if_pos rfl] at a; rw [if_neg ne.symm] at b ⊢; rw [split_same, forward]; split_ifs
      · exact ⟨P.square ne a b.1, Or.inl rfl⟩
      · exact ⟨b.1, Or.inr a⟩
    · rw [if_neg e] at a; rw [split_other S e]
      by_cases f : κ = μ
      · rw [if_pos f] at b ⊢; exact P.square e a.1 b
      · rw [if_neg f] at b ⊢; exact ⟨P.square ne a.1 b.1, a.2.imp id fun q => P.square e a.1 q⟩

/-- The patch after `m` splits. -/
def Patch.level {S : Sites X} (P : Patch S) : (m : ℕ) → Patch (S.level m)
  | 0 => P
  | m + 1 => (P.level m).split (dir m)

/-- All edge differences inside the patch are at most `D`. -/
def Near (S : Sites X) (P : Patch S) (U : Links X) (s : X → Pair) (D : ℝ) : Prop :=
  ∀ ν x, P.edge ν x → len ((fund U x ν).1 * s (S.step ν x) - s x) ≤ D

/-- The edge data of all splits, without the plaquettes. -/
def Splits (S : Sites X) (link : ∀ m, Links (Level X m)) : Prop :=
  ∀ m, Split (S.level m) (dir m) (link m) (link (m + 1)) ((1/4) ^ (m / 4) / 95)

/-! ## The nodes -/

/-- The edge differences fall by three in each round, up to a summable gain. -/
def EdgeDecay : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (S : Sites X) (link : ∀ m, Links (Level X m)), Splits S link →
    ∀ (P : Patch S) (s : X → Pair) (B D : ℝ), 0 ≤ B → 0 ≤ D → (∀ x, P.vert x → len (s x) ≤ B) → Near S P (link 0) s D →
      ∀ j, Near (S.level (4 * j)) (P.level (4 * j)) (link (4 * j)) (pull S link s (4 * j)) ((1/3) ^ j * (D + B / 5))

/-- A section of constant length and small differences stays long at all depths. -/
def LengthKept : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (S : Sites X) (link : ∀ m, Links (Level X m)), Splits S link →
    ∀ (P : Patch S) (s : X → Pair), (∀ x, P.vert x → len (s x) = 1) → Near S P (link 0) s (1/40) →
      ∀ j y, (P.level (4 * j)).vert y → 19 / 20 ≤ sq (pull S link s (4 * j) y)

/-- The refined section is linear in the data; each weight is a multiple of an isometry; only data of the patch enter at a vertex of the patch. -/
def Weights : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (S : Sites X) (link : ∀ m, Links (Level X m)) (m : ℕ) (y : Level X m),
    (∀ s : X → Pair, pull S link s m y = ∑ x, weight S link m y x * s x) ∧
    (∀ x, ∃ r : ℝ, 0 ≤ r ∧ ∀ v : Pair, len (weight S link m y x * v) = r * len v) ∧
    (∀ (P : Patch S) x, (P.level m).vert y → ¬ P.vert x → weight S link m y x = 0) ∧
    (∀ P : Patch S, (∀ ν, P.edge ν (base m y)) → (P.level m).vert y)

/-- The closed unit cube at `z`, with one unit vector carried from `z` to the sixteen corners. -/
def CubeData : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (S : Sites X) (U : Links X), S.Cubes → Defect S U (1/120) → ∀ z : X,
    ∃ P : Patch S, (∀ ν, P.edge ν z) ∧ (∀ x, P.vert x → ∃ c, x = corner S z c) ∧
      ∃ s : X → Pair, (∀ x, P.vert x → len (s x) = 1) ∧ Near S P U s (1/40)

/-- Counting: eight real coordinates on a grid, fewer than `K^8` conditions. -/
def Count : Prop :=
  ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] (q : Y → X → Pair) (K : ℕ),
    (∀ y, ∃ x, ∀ v : Pair, len v ≤ 17 * len (q y x * v)) → Fintype.card Y < K ^ 8 →
      ∃ s : X → Pair, (∀ x, len (s x) ≤ 1) ∧ ∀ y, 1 / (102 * K) ≤ len (∑ x, q y x * s x)

end
end IndexFour
