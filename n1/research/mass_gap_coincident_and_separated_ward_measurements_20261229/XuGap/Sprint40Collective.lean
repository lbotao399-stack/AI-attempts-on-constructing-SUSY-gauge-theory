import XuGap.Sprint40Plateau
import Mathlib.Analysis.Complex.Basic

/-!
# One pair of directions in the full, untransported fine Hessian

Use local gauge half-turns, skewness and inversion about a lattice site
in the unmarked vacuum. Inversion is *only* used on A. The marks need
not be invariant under it. Independent colors at different lattice
sites are essential. A column dressed to a common anchor is excluded.
-/

namespace XuGap.Sprint40.Probe

open Finset

variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

/-- A is the raw two-source coefficient in row-of-mean convention.
The flip equations encode invariance under an operation that negates
one component. For a repeated spin coordinate use skewness. -/
structure Frame (P : Probe I E) : Prop where
  contact : ∀ i, P.A (P.p i) (P.q i) = P.s
  left : ∀ i e, e ≠ P.q i → P.A (P.p i) e = -P.A (P.p i) e
  right : ∀ i e, e ≠ P.p i → P.A e (P.q i) = -P.A e (P.q i)
  gauge : ∀ i j, i ≠ j → P.U (P.p i) (P.q j) = -P.U (P.p i) (P.q j)
  skew : ∀ i j, P.V (P.q i) (P.p j) = -P.V (P.p j) (P.q i)

variable {P : Probe I E}

/-- Both factors of the unmarked amputation reduce to a single contact.
The marked mixed spin block is transposed between the two Jacobians. -/
theorem Frame.transpose (F : Frame P) (i j : I) :
    P.U (P.p i) (P.q j) = P.V (P.p j) (P.q i) := by
  have row : ∀ e, P.A (P.p i) e = if e = P.q i then P.s else 0 := by
    intro e
    by_cases h : e = P.q i
    · subst e
      simp [F.contact]
    · rw [if_neg h]
      linear_combination (F.left i e h) / 2
  have col : ∀ e, P.A e (P.q j) = if e = P.p j then P.s else 0 := by
    intro e
    by_cases h : e = P.p j
    · subst e
      simp [F.contact]
    · rw [if_neg h]
      linear_combination (F.right j e h) / 2
  rw [← undoLegendre P.A P.B P.U P.V P.inverse P.marked]
  simp only [Matrix.neg_apply, Matrix.mul_apply, row, col, ite_mul, zero_mul,
    sum_ite_eq', mem_univ, if_true, mul_ite, mul_zero, F.skew]
  linear_combination P.V (P.p j) (P.q i) * P.hs

/-- This statement does not assume inversion symmetry of the marked profiles. -/
theorem Frame.offsite (F : Frame P) (i j : I) (h : i ≠ j) :
    P.V (P.p i) (P.q j) = 0 := by
  rw [← F.transpose]
  linear_combination (F.gauge j i (Ne.symm h)) / 2

/-- One bilinear evaluation on the full classical field space.
There is no conjugation on these left Grassmann test coefficients. -/
noncomputable def collective (P : Probe I E) (x y : I → ℂ) : ℂ :=
  ∑ i, ∑ j, (x i * y j) * (P.s * P.V (P.p i) (P.q j))

theorem Frame.diagonal (F : Frame P) (x y : I → ℂ) :
    P.collective x y = ∑ i, (x i * y i) * (P.s * P.V (P.p i) (P.q i)) := by
  unfold collective
  refine sum_congr rfl fun i _ => ?_
  exact sum_eq_single_of_mem i (mem_univ i) fun j _ h => by
    rw [F.offsite i j (Ne.symm h), mul_zero, mul_zero]

/-- In particular x = 1 and y = weight give a single evaluation for
any plateau weight, including weights with sum zero. -/
theorem Frame.onePair (F : Frame P) (x y : I → ℂ)
    (h : ∀ i, x i * y i = P.weight i) :
    P.collective x y = P.direct := by
  rw [F.diagonal, ← P.plateau]
  unfold observed
  rw [undoLegendre P.A P.B P.U P.V P.inverse P.marked]
  simp_rw [F.transpose, h]

/-- Counting-norm cost of a pair of directions, for an actual bound on
the diagonal array. Equally scaling the two directions gives the sharp
power of the mesh in the separated application. -/
theorem Frame.directionBound (F : Frame P) (x y : I → ℂ) (B : ℝ)
    (hB : 0 ≤ B) (hu : ∀ i, ‖P.s * P.V (P.p i) (P.q i)‖ ≤ B) :
    ‖P.collective x y‖ ≤ B * ∑ i, (‖x i‖ ^ 2 + ‖y i‖ ^ 2) / 2 := by
  rw [F.diagonal, mul_sum]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [norm_mul, norm_mul]
  apply (mul_le_mul_of_nonneg_left (hu i) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
  rw [mul_comm _ B]
  apply mul_le_mul_of_nonneg_left _ hB
  rw [← sub_nonneg]
  calc
    0 ≤ (‖x i‖ - ‖y i‖) ^ 2 / 2 := by positivity
    _ = _ := by ring

end XuGap.Sprint40.Probe

#print axioms XuGap.Sprint40.Probe.Frame.transpose
#print axioms XuGap.Sprint40.Probe.Frame.offsite
#print axioms XuGap.Sprint40.Probe.Frame.diagonal
#print axioms XuGap.Sprint40.Probe.Frame.onePair
#print axioms XuGap.Sprint40.Probe.Frame.directionBound
