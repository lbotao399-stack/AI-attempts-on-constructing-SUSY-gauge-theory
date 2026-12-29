import XuGap.Sprint42TraceContacts
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic

/-!
Trace action (10)-(11) differentiates the integral with the two bare mass
insertions fixed. Current comparison matching (1)-(2) supplies the bare
coefficient map C. A path of fitted C's need not be differentiable for
the finite-endpoint compensation below. Only the derivative results require it.
-/
noncomputable section
namespace XuGap.Sprint42
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "M" => Matrix n n ℂ

/-- Raw pair W uses the basis of frozen insertions at the base coupling.
P transports the two fixed reference inputs into that basis. -/
def refPair (P W S : M) : M := Pᵀ * W * P - S

/-- Calibration uses separated profiles with the first insertion frozen.
H is their frozen pair at the current endpoint, the mixed pair is H P.
Restoring the *current* pair scalar precedes the change of both legs. -/
theorem endpoint_compensation (H P W S : M)
    (h : IsUnit H.det) (p : IsUnit P.det) :
    let J := (H⁻¹ * (H * P))⁻¹
    Jᵀ * (refPair P W S + S) * J = W := by
  dsimp only [refPair]
  rw [Matrix.nonsing_inv_mul_cancel_left H _ h, sub_add_cancel,
    mul_assoc, Matrix.mul_nonsing_inv_cancel_right P _ p, ← mul_assoc,
    ← Matrix.transpose_mul, Matrix.mul_nonsing_inv P p, Matrix.transpose_one, one_mul]

/-- Real coupling, complex ordered entries. No conjugation of the first
coefficient path is hidden in this definition. -/
def EntryDeriv (F : ℝ → M) (D : M) (r : ℝ) : Prop :=
  ∀ i j, HasDerivAt (fun t => F t i j) (D i j) r

omit [DecidableEq n] in
theorem EntryDeriv.prod {F G : ℝ → M} {D E : M} {r : ℝ}
    (f : EntryDeriv F D r) (g : EntryDeriv G E r) :
    EntryDeriv (fun t => F t * G t) (D * G r + F r * E) r := by
  intro i j
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.sum (A := fun k t => F t i k * G t k j)
    (fun k _ => (f i k).mul (g k j))

/-- The bare coefficient C includes h⁻² and all ordered inverse columns.
The two legs use P(t) = C(r)⁻¹ C(t), hence each tangent uses C(r)⁻¹ C'(r). -/
theorem transport_tangent {C : ℝ → M} {D : M} {r : ℝ}
    (c : EntryDeriv C D r) :
    EntryDeriv (fun t => (C r)⁻¹ * C t) ((C r)⁻¹ * D) r := by
  have h : EntryDeriv (fun _ => (C r)⁻¹) 0 r := by
    intro i j
    exact hasDerivAt_const _ _
  simpa only [zero_mul, zero_add] using h.prod c

theorem reference_derivative {P W S : ℝ → M} {D V J : M} {r : ℝ}
    (base : P r = 1) (p : EntryDeriv P D r) (w : EntryDeriv W V r)
    (s : EntryDeriv S J r) :
    EntryDeriv (fun t => refPair (P t) (W t) (S t))
      (Dᵀ * W r + V + W r * D - J) r := by
  have pt : EntryDeriv (fun t => (P t)ᵀ) Dᵀ r := fun i j => p j i
  have hp := (pt.prod w).prod p
  rw [base, Matrix.transpose_one, one_mul, one_mul, mul_one] at hp
  intro i j
  exact (hp i j).sub (s i j)

/-- The finite common trace coefficient at g=1, in connected normalization.
R is the ordinary common trace triple. E is the ordinary covariance of
old minus common trace. Y and Q are the other two ordinary covariances
in Trace action (11). K and S follow the exponent subtraction sign. -/
def traceResponse (x y m : ℂ) (R G S L K E Y Q D J : M) : M :=
  x • (triple R m S L G G K - m • (G - S)) +
  x • E + y • Y + Q +
  (Dᵀ * G + G * D) - x • (Lᵀ * G + G * L) + (x • K - J)

/-- Both source derivatives and the coincident scalar survive the change
from the bare action identity to the common connected trace. -/
theorem trace_response_exact {C W S : ℝ → M} {C' J : M} {r : ℝ}
    (hc : IsUnit (C r).det) (c : EntryDeriv C C' r) (s : EntryDeriv S J r)
    (x y m : ℂ) (R L K E Y Q : M)
    (w : EntryDeriv W (x • (R - m • W r + E) + y • Y + Q) r) :
    EntryDeriv (fun t => refPair ((C r)⁻¹ * C t) (W t) (S t))
      (traceResponse x y m R (W r) (S r) L K E Y Q ((C r)⁻¹ * C') J) r := by
  have h := reference_derivative (Matrix.nonsing_inv_mul (C r) hc)
    (transport_tangent c) w s
  unfold traceResponse
  rw [connected_triple]
  convert h using 1
  simp only [smul_add, smul_sub]
  abel

omit [Fintype n] [DecidableEq n] in
/-- A finite-cutoff check on all terms that are invisible to disjoint
mass tests. The response missing just the scalar correction agrees exactly
when the two scalar readings cancel. -/
theorem scalar_obstruction (A : M) (x : ℂ) (K J : M) :
    A + (x • K - J) = A ↔ x • K = J := by
  rw [add_eq_left, sub_eq_zero]

end XuGap.Sprint42

#print axioms XuGap.Sprint42.endpoint_compensation
#print axioms XuGap.Sprint42.EntryDeriv.prod
#print axioms XuGap.Sprint42.transport_tangent
#print axioms XuGap.Sprint42.reference_derivative
#print axioms XuGap.Sprint42.trace_response_exact
#print axioms XuGap.Sprint42.scalar_obstruction
