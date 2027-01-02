import PhysicalPair
import QuaternionPair

/-! # The physical gluino doublet in the original spin order -/
namespace Paper.Occupied
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

/-- The chiral, coloured pair containing the specified spin component. -/
def spinColour (p : Component N) : (Lattice N × Bool) × Fin 3 :=
  ((p.1, decide (p.2.1.val < 2)), p.2.2)

theorem spinColour_cases (p : Component N) :
    p = colourLeft (spinColour p) ∨ p = colourRight (spinColour p) := by
  obtain ⟨x, α, i⟩ := p
  fin_cases α <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem amplitude_pair_norms (hu : Regular U) (p q : (Lattice N × Bool) × Fin 3)
    (hpq : p.1.1 ≠ q.1.1) :
    ‖amplitude cut U (gen (colourLeft p) * gen (colourLeft q))‖ =
      ‖amplitude cut U (gen (colourRight p) * gen (colourRight q))‖ ∧
    ‖amplitude cut U (gen (colourLeft p) * gen (colourRight q))‖ =
      ‖amplitude cut U (gen (colourRight p) * gen (colourLeft q))‖ := by
  have hc (i : (Lattice N × Bool) × Fin 3) : ‖colourChirality i‖ = 1 := by
    unfold colourChirality
    split <;> simp
  have h₁ := congrArg norm (fiber_pair_LL cut U hu p q)
  have h₂ := congrArg norm (fiber_pair_LR cut U hu p q)
  rw [physical_pair cut U hu (colourLeft p) (colourLeft q) hpq,
      physical_pair cut U hu (colourRight p) (colourRight q) hpq] at h₁
  rw [physical_pair cut U hu (colourLeft p) (colourRight q) hpq,
      physical_pair cut U hu (colourRight p) (colourLeft q) hpq] at h₂
  simp only [norm_star, norm_mul, norm_neg, hc, one_mul] at h₁ h₂
  exact ⟨h₁, h₂⟩

/-- Both rows of each chiral block have exactly the same squared norm. -/
theorem physical_spin_sum (hu : Regular U) (p : Component N)
    (q : (Lattice N × Bool) × Fin 3) (hpq : p.1 ≠ q.1.1) :
    ‖amplitude cut U (gen p * gen (colourLeft q))‖^2 +
      ‖amplitude cut U (gen p * gen (colourRight q))‖^2 =
    ‖amplitude cut U (gen (colourLeft (spinColour p)) * gen (colourLeft q))‖^2 +
      ‖amplitude cut U (gen (colourLeft (spinColour p)) * gen (colourRight q))‖^2 := by
  rcases spinColour_cases p with h|h
  · conv_lhs => rw [h]
  · obtain ⟨h₁, h₂⟩ := amplitude_pair_norms cut U hu (spinColour p) q hpq
    conv_lhs => rw [h]
    rw [h₁, h₂, add_comm]

theorem physical_spin_sq (hu : Regular U) (p q : Component N) (hpq : p.1 ≠ q.1) :
    ‖amplitude cut U (gen p * gen q)‖^2 ≤
      ‖amplitude cut U (gen (colourLeft (spinColour p)) * gen (colourLeft (spinColour q)))‖^2 +
      ‖amplitude cut U (gen (colourLeft (spinColour p)) * gen (colourRight (spinColour q)))‖^2 := by
  refine le_trans ?_ (physical_spin_sum cut U hu p (spinColour q) hpq).le
  rcases spinColour_cases q with h|h
  · conv_lhs => rw [h]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · conv_lhs => rw [h]
    exact le_add_of_nonneg_left (sq_nonneg _)

theorem physical_spin_bound (hu : Regular U)
    (B : ((Lattice N × Bool) × Fin 3) → ((Lattice N × Bool) × Fin 3) → ℝ)
    (hB : ∀ p q, p.1.1 ≠ q.1.1 →
      ‖amplitude cut U (gen (colourLeft p) * gen (colourLeft q))‖^2 +
        ‖amplitude cut U (gen (colourLeft p) * gen (colourRight q))‖^2 ≤ B p q)
    (x y : Lattice N) (hxy : x ≠ y) (α β : Fin 4) (i j : Fin 3) :
    ‖amplitude cut U (gen (x,α,i) * gen (y,β,j))‖^2 ≤
      B ((x, decide (α.val < 2)),i) ((y, decide (β.val < 2)),j) :=
  (physical_spin_sq cut U hu (x,α,i) (y,β,j) hxy).trans (hB _ _ hxy)

end
end Paper.Occupied
