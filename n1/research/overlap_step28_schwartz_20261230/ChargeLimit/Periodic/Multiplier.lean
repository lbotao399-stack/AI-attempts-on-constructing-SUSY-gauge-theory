import ChargeLimit.Periodic.Face

/-! Uniform analytic bounds for the face, including the second Wilson insertion at the same link. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
open FiniteDet (momentum slot)
open Screening (mesh mesh_pos)
open Infrared (z)
variable {N : ℕ+} {h m n K : ℝ} {u v w : Space} {x y : Lattice N}
  {i j a b : Fin 4} {c : Root} {s : Bool} {t : ℂ}
open RealWave (Pair)
open FiniteDet (flat move translate)
open scoped ComplexConjugate
open FlatGauge (block Uop F B scale χ)
open FiniteDet (coeff signal)
variable {a₁ a₂ b₁ b₂ d e g k : Fin 4} {α β γ δ X Y U V Z : ℂ}

def faceConstant := Real.exp 32 * (Real.exp 8 + Real.exp 8)

lemma face_positive : 0 < faceConstant := by unfold faceConstant; positivity

lemma exp_bound (h : ‖α‖ ≤ K) : ‖Complex.exp α‖ ≤ Real.exp K := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans h)

lemma trig_bound (h : ‖α‖ ≤ K) :
    ‖Complex.cos α‖ ≤ Real.exp K ∧ ‖Complex.sin α‖ ≤ Real.exp K := by
  have he := exp_bound (show ‖α * Complex.I‖ ≤ K by simpa using h)
  have hf := exp_bound (show ‖-α * Complex.I‖ ≤ K by simpa using h)
  rw [Complex.cos,Complex.sin,norm_div,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_ofNat]
  exact ⟨by linarith [(norm_add_le _ _).trans (add_le_add he hf)],
    by linarith [(norm_sub_le _ _).trans (add_le_add hf he)]⟩

lemma factor_bound (c : Root) (d e : Fin 4) (hu : ‖U‖ ≤ 16) (hv : ‖V‖ ≤ 8) :
    ‖factor ((charge c:ℂ) * Complex.I) ((charge c:ℂ) * Complex.I / 2 * order d e) U V‖ ≤
      faceConstant := by
  have h₁ : ‖(charge c:ℂ) * Complex.I‖ ≤ 2 := by simpa using charge_norm c
  have h₂ : ‖(charge c:ℂ) * Complex.I / 2 * order d e‖ ≤ 1 := by
    rw [norm_mul,norm_div,Complex.norm_ofNat]
    exact mul_le_one₀ (by linarith) (norm_nonneg _) (order_norm _ _)
  have hx := exp_bound (show ‖(charge c:ℂ) * Complex.I * U‖ ≤ 32 by
    rw [norm_mul]
    exact (mul_le_mul h₁ hu (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
  obtain ⟨hc,hs⟩ := trig_bound hv
  have hy := (norm_sub_le _ _).trans (add_le_add hc ((norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) h₂ |>.trans hs)))
  exact (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) (Real.exp_pos _).le)

end ChargeLimit.VectorLoop.WindowBound
