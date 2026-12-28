import LocalBounds.BoxDerivative
/-! Divide the actual ray derivative on one compact patch, without Wilson multipliers. -/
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


def Compose.axisInverse (f : CompactTransfer)
    (hf : ∀ k ∈ tsupport f.f, rayCoordinate z k ≠ 0) : CompactTransfer where
  f k := f.f k * (rayCoordinate z k : ℂ)⁻¹
  smooth := patch_reciprocal f.smooth (rayCoordinate z) hf
  compact := f.compact.mul_right

theorem Compose.patch_derivative (g : Generators m) (f : CompactTransfer)
    (hf : ∀ k ∈ tsupport f.f, rayCoordinate z k ≠ 0)
    (he : 0 < e) (hρ : 0 < ρ) (A : Op H) :
    partialSum g he.le (rayWeights z) (operatorTest m e (atScale (axisInverse f hf) e ρ) A) =
      Complex.I • (((e*ρ : ℝ) : ℂ) • operatorTest m e (atScale f e ρ) A) := by
  rw [transfer_derivative g he,← transfer_line m e A (atScale f e ρ)]
  apply congrArg (fun B : Op H => Complex.I • B)
  rw [← map_smul]
  apply congrArg (transferLine m e A)
  funext k
  let t := (ratio e ρ)⁻¹
  change f.f (t • k) * (rayCoordinate z (t • k) : ℂ)⁻¹ * (rayCoordinate z k : ℂ) =
    ((e*ρ : ℝ) : ℂ) * f.f (t • k)
  by_cases hk : f.f (t • k) = 0
  · simp [hk]
  have hn := hf _ (subset_closure (s:=Function.support f.f) hk)
  have nz : rayCoordinate z k ≠ 0 := by
    intro h
    apply hn
    rw [map_smul,h,smul_zero]
  rw [map_smul,smul_eq_mul,Complex.ofReal_mul,show t = (e*ρ)⁻¹ by rw [← ratio_eq he hρ],
    Complex.ofReal_inv,mul_inv_rev _ (rayCoordinate z k : ℂ),inv_inv]
  have hc := Complex.ofReal_ne_zero.mpr nz
  field_simp
  ring

theorem Compose.patch_test_bound (q : Charges g φ) (hd : det z (perp z) = 1)
    (f : CompactTransfer) (hf : ∀ k ∈ tsupport f.f, rayCoordinate z k ≠ 0)
    (he : 0 < e) (hρ : 0 < ρ) (A B C : Op H)
    (h : let S := rayAlgebra q.physical hd
         B = S.cutQ q.cut he.le 0 * A - A * S.cutQ q.cut he.le 0 ∧
         C = S.cutBar q.cut he.le 0 * A - A * S.cutBar q.cut he.le 0) :
    (e*ρ) * ‖operatorTest m e (atScale f e ρ) A‖ ≤
      2 * Real.sqrt e * (‖operatorTest m e (atScale (axisInverse f hf) e ρ) B‖ +
        ‖operatorTest m e (atScale (axisInverse f hf) e ρ) C‖) := by
  obtain ⟨u,w⟩ := test_variations q hd he (atScale (axisInverse f hf) e ρ) h
  have b := ray_double_bound q hd he.le (operatorTest m e (atScale (axisInverse f hf) e ρ) A)
  dsimp only at b
  rw [patch_derivative g f hf he hρ,norm_smul,norm_smul,Complex.norm_I,one_mul,
    Complex.norm_real,Real.norm_of_nonneg (mul_pos he hρ).le] at b
  rw [u,w]
  exact b

theorem Compose.patch_word_bound (q : Charges g φ) (hd : det z (perp z) = 1)
    (f : CompactTransfer) (hf : ∀ k ∈ tsupport f.f, rayCoordinate z k ≠ 0)
    (he : 0 < e) (hρ : 0 < ρ) (hw : wholeBounds s P M N) :
    let Y := operatorTest m e (atScale (axisInverse f hf) e ρ)
    let Q := rayOp q z
    (e*ρ) * ‖operatorTest m e (atScale f e ρ) (wordValue s P e)‖ ≤
      2 * Real.sqrt e * (‖Y (wordValue s (wordBracket Q P) e)‖ +
        ‖Y (wordValue s (wordBracket Q.dagger P) e)‖) :=
  patch_test_bound q hd f hf he hρ _ _ _ (ray_limits q hd hw he)

#print axioms XuGap.Compose.patch_derivative
#print axioms XuGap.Compose.patch_test_bound
#print axioms XuGap.Compose.patch_word_bound
end XuGap
