import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
Finite trace and two charged masses. Row i and column j refer to ordered *linear*
mass sources. The reflected test supplies invertibility after a fixed change of
the first basis. Nothing here identifies two coincident-product prescriptions.
See Schedule products (2),(4),(8), Translations (5), Field equations (18a)
and Current comparison matching (1),(2),(5).
-/
namespace XuGap.Sprint42
open scoped Matrix

section Pair
variable {k n : Type*} [CommRing k] [Fintype n]
local notation "M" => Matrix n n k

/-- Normalized three-source expectation from the even exponential.
R is the ordinary trace times two bare masses. m is the trace mean.
A and B have respectively the first and second test multiplied by g.
S and K are the subtracted pair and triple scalars, including translations. -/
def triple (R : M) (m : k) (S L A B K : M) : M :=
  R - m • S + Lᵀ * A + B * L - K

/-- Subtracting the corrected mass pair removes only the disjoint scalar block.
This needs no vanishing of the trace mean. -/
theorem connected_triple (R G : M) (m : k) (S L A B K : M) :
    triple R m S L A B K - m • (G - S) =
      (R - m • G) + Lᵀ * A + B * L - K := by
  unfold triple
  rw [smul_sub]
  abel

variable [DecidableEq n]

/-- The entire trace-mass contact in the physical input basis from a plateau
on the second mass support. H is the ordinary first-by-second two-point matrix. -/
noncomputable def plateauRead (H T R : M) : M := H⁻¹ * (T - R)

theorem plateau_exact (H R L : M) (h : IsUnit H.det) (m : k) :
    plateauRead H (triple R m 0 L 0 H 0) R = L := by
  simp only [plateauRead, triple, smul_zero, sub_zero, mul_zero, add_zero,
    add_sub_cancel_left]
  exact Matrix.nonsing_inv_mul_cancel_left H L h

/-- The opposite plateau measures the other leg with the transpose on the left. -/
theorem opposite_plateau (H R L : M) (h : IsUnit H.det) (m : k) :
    (triple R m 0 L H 0 0 - R) * H⁻¹ = Lᵀ := by
  simp only [triple, smul_zero, sub_zero, zero_mul, add_zero, add_sub_cancel_left]
  exact Matrix.mul_nonsing_inv_cancel_right H Lᵀ h

/-- One common calibration measures the signed old-minus-common coefficient.
R₁ and R₂ are separately retained, even when their trace classes agree. -/
theorem matched_difference (H R₁ R₂ L₁ L₂ : M) (h : IsUnit H.det) (m₁ m₂ : k) :
    H⁻¹ * ((triple R₁ m₁ 0 L₁ 0 H 0 - triple R₂ m₂ 0 L₂ 0 H 0) - (R₁ - R₂)) =
      L₁ - L₂ := by
  rw [show ∀ a b c d : M, a - b - (c - d) = (a - c) - (b - d) by
    intro a b c d; abel, mul_sub]
  exact congrArg₂ (· - ·) (plateau_exact H R₁ L₁ h m₁) (plateau_exact H R₂ L₂ h m₂)

/-- Reconstruct the positive-sign subtraction K from the connected trace
observation T, ordinary covariance C, and the two ordinary pair matrices. -/
def scalarRead (C T L A B : M) : M := C + Lᵀ * A + B * L - T

theorem scalar_exact (H R₀ R G S L A B K : M) (h : IsUnit H.det) (m₀ m : k) :
    scalarRead (R - m • G) (triple R m S L A B K - m • (G - S))
      (plateauRead H (triple R₀ m₀ 0 L 0 H 0) R₀) A B = K := by
  rw [connected_triple, plateau_exact H R₀ L h m₀]
  unfold scalarRead
  abel

/-- The actual upward coefficient with zero anchor is recovered without
approximating an inhomogeneous reading by a singleton Gram measurement.
B is the homogeneous mass column, V the pair column, Z the downward reading.
Index zero here is the pair reference. -/
theorem signed_readings (B V Z F : ℕ → M) (N : ℕ)
    (units : ∀ i ≤ N, IsUnit (B i).det) (start : V 0 = 0)
    (col : ∀ i < N, B (i+1) = F i * B i)
    (step : ∀ i < N, V (i+1) = F i * (V i - Z i)) :
    (B N)⁻¹ * V N = -∑ i ∈ Finset.range N, (B i)⁻¹ * Z i := by
  induction N with
  | zero => simp [start]
  | succ N ih =>
    have h : V (N+1) = B (N+1) * ((B N)⁻¹ * (V N - Z N)) := by
      rw [step N (Nat.lt_succ_self N), col N (Nat.lt_succ_self N), mul_assoc,
        Matrix.mul_nonsing_inv_cancel_left _ _ (units N (Nat.le_succ N))]
    rw [h, Matrix.nonsing_inv_mul_cancel_left _ _ (units _ le_rfl), mul_sub,
      ih (fun i hi => units i (Nat.le.step hi))
        (fun i hi => col i (Nat.lt_succ_of_lt hi))
        (fun i hi => step i (Nat.lt_succ_of_lt hi)), Finset.sum_range_succ]
    abel

end Pair

section Four
variable {k : Type*} [CommRing k]

/-- One neutral trace and three charged spectators in the even source algebra.
The entries a,b,c are the signed one-hit fields. The p's subtract mass pairs
and the q's subtract triples containing the trace. There is no charged scalar
or field of weight at most one on the full set. -/
def fourWord (t u v w a b c p₁₂ p₁₃ p₂₃ q₁₂ q₁₃ q₂₃ : k) : k :=
  t*u*v*w + a*v*w + b*u*w + c*u*v
    - p₁₂*t*w - p₁₃*t*v - p₂₃*t*u
    - q₁₂*w - q₁₃*v - q₂₃*u - a*p₂₃ - b*p₁₃ - c*p₁₂

theorem four_regroup (t u v w a b c p₁₂ p₁₃ p₂₃ q₁₂ q₁₃ q₂₃ : k) :
    fourWord t u v w a b c p₁₂ p₁₃ p₂₃ q₁₂ q₁₃ q₂₃ =
      t*(u*v*w - p₁₂*w - p₁₃*v - p₂₃*u) +
      a*(v*w - p₂₃) + b*(u*w - p₁₃) + c*(u*v - p₁₂) -
      q₁₂*w - q₁₃*v - q₂₃*u := by
  unfold fourWord
  ring

end Four
end XuGap.Sprint42

#print axioms XuGap.Sprint42.connected_triple
#print axioms XuGap.Sprint42.plateau_exact
#print axioms XuGap.Sprint42.opposite_plateau
#print axioms XuGap.Sprint42.matched_difference
#print axioms XuGap.Sprint42.scalar_exact
#print axioms XuGap.Sprint42.signed_readings
#print axioms XuGap.Sprint42.four_regroup
