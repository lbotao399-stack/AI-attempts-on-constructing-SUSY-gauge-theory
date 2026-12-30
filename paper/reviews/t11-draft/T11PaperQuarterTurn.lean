import Paper.Step04
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Proposed Paper-level finite quarter-turn corollary, separate from the multiscale theorem. -/
namespace Paper
open Matrix Complex

lemma quarter_index_phase (k : ℤ) :
    Complex.exp (I * ((Real.pi / 2 : ℝ) : ℂ) * (4 * (k : ℂ))) = 1 := by
  rw [show I * ((Real.pi / 2 : ℝ) : ℂ) * (4 * (k : ℂ)) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

variable {N : ℕ+} (cut : Lattice N) (U : GaugeField N)

/-- The quarter-turn is an exact finite symmetry, not merely an anomalous identity. -/
theorem quarter_chiral_identity (h : Regular U)
    (hi : ∃ k : ℤ, latticeIndex cut U = 4*k) (J : FieldOp N) :
    gluinoIntegral cut U 0
        ((chiralRotation cut U (Real.pi / 2))ᵀ * J * chiralRotation cut U (Real.pi / 2)) =
      gluinoIntegral cut U 0 J := by
  obtain ⟨k,hk⟩ := hi
  rw [chiral_identity cut U h, hk, quarter_index_phase, one_mul]

/-- Direct combination of Paper's actual blocked index theorem and finite chiral identity.
The admissible cutoff bound is the witness produced by the index theorem, not an arbitrary
regularity bound. -/
theorem quarter_chiral_blocked : ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ ε > (0:ℝ),
    ∀ (M : ℕ+) (cut : Lattice (M*2*B)) (U : GaugeField (M*2*B*2)),
      (∀ x i j, i ≠ j → ‖(plaquette U x i j).val-1‖ ≤ ε) →
        ∀ J : FieldOp (M*2*B),
          gluinoIntegral cut (fermionLinks U) 0
            ((chiralRotation cut (fermionLinks U) (Real.pi / 2))ᵀ * J *
              chiralRotation cut (fermionLinks U) (Real.pi / 2)) =
          gluinoIntegral cut (fermionLinks U) 0 J := by
  obtain ⟨B₀,hB₀⟩ := index_multiple
  refine ⟨B₀, fun B hB => ?_⟩
  obtain ⟨ε,hε,h⟩ := hB₀ B hB
  refine ⟨ε,hε,fun M cut U hU J => ?_⟩
  obtain ⟨hr,hi⟩ := h M cut U hU
  exact quarter_chiral_identity cut (fermionLinks U) hr hi J

end Paper
