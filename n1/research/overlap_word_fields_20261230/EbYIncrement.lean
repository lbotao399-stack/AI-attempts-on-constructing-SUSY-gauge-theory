import EbYSlice
import EbWSums

/-! The loss (scale n)^(-N) cancels all but one power of the difference.
Thus the two mixed terms each cost one geometric step. -/
noncomputable section
open Filter Topology Set
open scoped NNReal
open GoT GoT.Theory FieldReconstruction InsertionEstimate ChiralValues WordEstimate OsReflection
open WordShift
namespace SlabTransfer
variable {T : Theory} {I : Type} {C : ℝ≥0 → I → I} {E : I → T.U.smooth}
variable {B : T.U.BorelCalculus} {A : I → I → ℂ} {D : ℝ} {N : ℕ}

def entry (C : ℝ≥0 → I → I) (A : I → I → ℂ) (N n : ℕ) (x y : I →₀ ℂ) : ℂ :=
  form A (low (shift C (step n)) (N+1) y) (low (shift C (step n)) (N+1) x)

theorem absorb (n N : ℕ) (X Y D : ℝ) :
    D * (scale n ^ N)⁻¹ * (scale n ^ (N+1) * X) * Y +
      D * (scale n ^ N)⁻¹ * X * (scale n ^ (N+1) * Y) =
        2 * scale n * (D * X * Y) := by
  have h := scale_pos n
  rw [pow_succ]
  field_simp
  ring

theorem increment (s : T.U.SpectrumIn forwardCone) (g : ShiftedWords B C E) (r : Retreat C)
    (d : 0 ≤ D) (a : Sharp C E A D N) (n : ℕ) (x y : I →₀ ℂ) :
    ‖entry C A N (n+1) x y - entry C A N n x y‖ ≤
      2 * scale (n+1) * (D * weight E (N+1) x * weight E (N+1) y) := by
  unfold entry
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (form A (low (shift C (step (n+1))) (N+1) y) (low (shift C (step n)) (N+1) x)) _).trans ?_
  rw [← WordEstimate.sub_right,← WordEstimate.sub_left,← absorb (n+1) N]
  exact add_le_add
    (use_bound d a (difference g r n (N+1) x) (current s g (n+1) (N+1) y))
    (use_bound d a (previous s g r n (N+1) x) (difference g r n (N+1) y))

theorem uniform (s : T.U.SpectrumIn forwardCone) (g : ShiftedWords B C E) (r : Retreat C)
    (d : 0 ≤ D) (a : Sharp C E A D N) (x y : I →₀ ℂ) (n : ℕ) :
    ‖entry C A N n x y‖ ≤
      (3 - 2 * scale n) * (D * weight E (N+1) x * weight E (N+1) y) := by
  induction n with
  | zero =>
    have h := use_bound d a (current s g 0 (N+1) x) (current s g 0 (N+1) y)
    norm_num [scale,entry] at h ⊢
    exact h
  | succ n ih =>
    have z := increment s g r d a n x y
    have u := norm_add_le (entry C A N (n+1) x y - entry C A N n x y) (entry C A N n x y)
    rw [sub_add_cancel] at u
    refine u.trans ((add_le_add z ih).trans_eq ?_)
    rw [scale_double]
    ring

#print axioms SlabTransfer.entry
#print axioms SlabTransfer.absorb
#print axioms SlabTransfer.increment
#print axioms SlabTransfer.uniform
end SlabTransfer
