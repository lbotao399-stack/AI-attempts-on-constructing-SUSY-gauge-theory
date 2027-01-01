import IndexFour.Section

/-! # Interpolation weights and their support -/

namespace IndexFour
namespace Weight

open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01

/-- The bottom row of a quaternion matrix is determined by its top row. -/
def IsQuat (A : Pair) : Prop :=
  A 1 0 = -star (A 0 1) ∧ A 1 1 = star (A 0 0)

variable {A B : Pair}

lemma IsQuat.add (ha : IsQuat A) (hb : IsQuat B) : IsQuat (A + B) := by
  simp [IsQuat, ha.1, ha.2, hb.1, hb.2, add_comm]

lemma IsQuat.smul (t : ℝ) (ha : IsQuat A) : IsQuat ((t : ℂ) • A) := by
  simp [IsQuat, ha.1, ha.2, Complex.star_def, mul_comm]

lemma IsQuat.mul (ha : IsQuat A) (hb : IsQuat B) : IsQuat (A * B) := by
  constructor <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha.1, ha.2, hb.1, hb.2]
  ring

lemma quat_fundamental (u : SU2) : IsQuat (fundamental u) := by
  rw [fundamental_form]
  exact ⟨rfl, rfl⟩

/-- The two columns are orthogonal and have the same squared length. -/
lemma IsQuat.gram (ha : IsQuat A) :
    Aᴴ * A = ((‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 : ℝ) : ℂ) • (1 : Pair) := by
  have h (z : ℂ) : (‖z‖ : ℂ) ^ 2 = star z * z := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, ha.1, ha.2, h] <;> ring

/-- A quaternion acts by a uniform length factor, including when the factor is zero. -/
lemma IsQuat.scale (ha : IsQuat A) : ∃ r : ℝ, 0 ≤ r ∧ ∀ v : Pair, len (A * v) = r * len v := by
  let d := ‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2
  have hd : 0 ≤ d := by unfold d; positivity
  refine ⟨Real.sqrt d, Real.sqrt_nonneg _, fun v => ?_⟩
  have hs : sq (A * v) = d * sq v := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, sq_trace, sq_trace, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Aᴴ, ha.gram, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [len, hs, Real.sqrt_mul hd, len]

variable {X : Type} [DecidableEq X] (S : Sites X) (link : ∀ m, Links (Level X m))

/-- Each split distributes over the sum of the original data with matrix coefficients. -/
lemma expansion [Fintype X] (s : X → Pair) (m : ℕ) (y : Level X m) :
    pull S link s m y = ∑ x, weight S link m y x * s x := by
  unfold weight
  induction m with
  | zero =>
    change s y = ∑ x, (if y = x then (1 : Pair) else 0) * s x
    simp [ite_mul]
  | succ m ih =>
    simp only [pull, stretch, ih, Matrix.mul_sum, Finset.smul_sum, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_assoc, Finset.sum_add_distrib]

/-- Interpolating the point datum uses only real coefficients and quaternion links. -/
lemma quat (m : ℕ) (y : Level X m) (x : X) : IsQuat (weight S link m y x) := by
  unfold weight
  induction m with
  | zero =>
    change IsQuat (if y = x then 1 else 0)
    split <;> simp [IsQuat, Matrix.one_apply]
  | succ m ih =>
    rw [pull, stretch]
    exact ((ih _).smul _).add (((quat_fundamental _).mul (ih _)).smul _)

/-- A datum outside the patch contributes zero, even at a vertex without a split edge. -/
lemma support (P : Patch S) (x : X) (hx : ¬ P.vert x) (m : ℕ) (y : Level X m)
    (hy : (P.level m).vert y) : weight S link m y x = 0 := by
  unfold weight
  induction m with
  | zero =>
    change (if y = x then (1 : Pair) else 0) = 0
    have ne : (y : X) ≠ x := fun e => hx (e ▸ (show P.vert y from hy))
    exact if_neg ne
  | succ m ih =>
    change (P.level m).vert y.1 ∧ (y.2 = 0 ∨ (P.level m).edge (dir m) y.1) at hy
    rw [pull, stretch, ih _ hy.1]
    rcases hy.2 with h | h
    · simp [h]
    · simp [ih _ ((P.level m).right h)]

omit [DecidableEq X] in
/-- Having all outgoing edges at the base persists at every descendant. -/
lemma edges (P : Patch S) (m : ℕ) (y : Level X m) (h : ∀ ν, P.edge ν (base m y)) :
    ∀ ν, (P.level m).edge ν y := by
  induction m with
  | zero => exact h
  | succ m ih =>
    have e := ih y.1 h
    intro ν
    change if ν = dir m then (P.level m).edge (dir m) y.1
      else (P.level m).edge ν y.1 ∧ (y.2 = 0 ∨ (P.level m).edge (dir m) y.1)
    split
    · exact e _
    · exact ⟨e _, Or.inr (e _)⟩

end Weight

/-- The expansion, length factor and patch properties of the interpolation weights. -/
theorem weights : Weights := by
  intro X _ _ S link m y
  exact ⟨fun s => Weight.expansion S link s m y,
    fun x => (Weight.quat S link m y x).scale,
    fun P x hy hx => Weight.support S link P x hx m y hy,
    fun P h => (P.level m).left (Weight.edges S P m y h 0)⟩

end IndexFour

example : IndexFour.Weights := IndexFour.weights
#print axioms IndexFour.weights
