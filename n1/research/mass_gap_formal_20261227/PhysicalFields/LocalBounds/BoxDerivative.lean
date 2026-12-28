import LocalBounds.RayMixed
import LocalBounds.Reciprocal
import LocalBounds.BracketBounds

/-!
# Dividing by the ray derivative on the actual support

No reciprocal is used off the test support. Both tested variations are
evaluated on the same inner test before division by the energy-radius
product.
-/
noncomputable section
open MeasureTheory Set Topology Filter Asymptotics
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open UniformGradient Compose Displace.Terms
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4500

local notation "lo" => 𝓝[>] (0:ℝ)

open Continuum (Sector Motion Ops Generators Charges)
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Continuum.Motion s}
    {g : Continuum.Generators m} {φ : Continuum.Grading s} {e : ℝ}

open Continuum (Point)
variable {z : Z}
variable {L : Finset Chart} {v : ℂ} {ρ : ℝ}
    {P : ℕ → Ops D} {M : ℝ} {N : ℕ}

theorem Compose.inner_derivative (g : Generators m) (hv : v ≠ 0) (p : Probe L)
    (he : 0 < e) (hρ : 0 < ρ) (A : Op H) :
    partialSum g he.le (rayWeights p.spinor) (operatorTest m e (innerTest hv p ρ e) A) =
      Complex.I • (((e*ρ : ℝ) : ℂ) • operatorTest m e (inverseAt hv p ρ e) A) := by
  rw [transfer_derivative g he,← transfer_line m e A (inverseAt hv p ρ e)]
  apply congrArg (fun B : Op H => Complex.I • B)
  rw [← map_smul]
  apply congrArg (transferLine m e A)
  funext k
  rw [Pi.smul_apply,smul_eq_mul,inner_formula hv p hρ he]
  by_cases hk : (inverseAt hv p ρ e).f k = 0
  · simp [hk]
  have nz : (rayCoordinate p.spinor k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (inverse_support hv p ρ e k (subset_closure (s:=Function.support (inverseAt hv p ρ e).f) hk))
  rw [mul_assoc,mul_assoc,inv_mul_cancel₀ nz,mul_one]

theorem Compose.variation_test_bound (q : Charges g φ) (hv : v ≠ 0) (p : Probe L)
    (he : 0 < e) (hρ : 0 < ρ) (A B C : Op H)
    (h : let S := rayAlgebra q.physical (companion p)
         B = S.cutQ q.cut he.le 0 * A - A * S.cutQ q.cut he.le 0 ∧
         C = S.cutBar q.cut he.le 0 * A - A * S.cutBar q.cut he.le 0) :
    (e*ρ) * ‖operatorTest m e (inverseAt hv p ρ e) A‖ ≤
      2 * Real.sqrt e * (‖operatorTest m e (innerTest hv p ρ e) B‖ +
        ‖operatorTest m e (innerTest hv p ρ e) C‖) := by
  obtain ⟨u,w⟩ := test_variations q (companion p) he (innerTest hv p ρ e) h
  have b := ray_double_bound q (companion p) he.le (operatorTest m e (innerTest hv p ρ e) A)
  dsimp only at b
  rw [inner_derivative g hv p he hρ,norm_smul,norm_smul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_of_nonneg (mul_pos he hρ).le] at b
  rw [u,w]
  exact b

theorem Compose.variation_word_bound (q : Charges g φ) (hv : v ≠ 0) (p : Probe L)
    (he : 0 < e) (hρ : 0 < ρ) (hw : wholeBounds s P M N) :
    let Y := operatorTest m e (innerTest hv p ρ e)
    let Q := rayOp q p.spinor
    (e*ρ) * ‖operatorTest m e (inverseAt hv p ρ e) (wordValue s P e)‖ ≤
      2 * Real.sqrt e * (‖Y (wordValue s (wordBracket Q P) e)‖ +
        ‖Y (wordValue s (wordBracket Q.dagger P) e)‖) :=
  variation_test_bound q hv p he hρ _ _ _ (ray_limits q (companion p) hw he)

#print axioms XuGap.Compose.inner_derivative
#print axioms XuGap.Compose.variation_test_bound
#print axioms XuGap.Compose.variation_word_bound
end XuGap
